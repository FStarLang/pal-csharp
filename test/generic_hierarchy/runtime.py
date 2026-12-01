#!/usr/bin/env python3
"""Check CLR results and the corresponding inherited/self/base call targets."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]

for caller, callee in (
    ("InheritedChild_ReadThrough", "InheritedChild_Read"),
    ("InheritedChild_Read", "InheritedChild___base_InheritedCell_Read"),
    ("InheritedChild___base_InheritedCell_Replace", "InheritedChild_ReadThrough"),
    ("InheritedChild_Snapshot", "InheritedChild_Read"),
    ("ConstructionLeaf__ctor", "ConstructionLeaf_Read"),
):
    body = (HERE / "out" / f"Func_{caller}.fst").read_text()
    if f"func_{callee} " not in body:
        raise SystemExit(f"{caller} did not select {callee}")

with tempfile.TemporaryDirectory(prefix="dispatch-runtime-", dir=HERE / "obj") as work:
    work = Path(work)
    (work / "Runtime.csproj").write_text(f"""
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <OutputType>Exe</OutputType>
    <TargetFramework>net10.0</TargetFramework>
    <Nullable>enable</Nullable>
  </PropertyGroup>
  <ItemGroup>
    <ProjectReference Include="{ROOT / 'src/Pal.Annotations/Pal.Annotations.csproj'}" />
    <Compile Include="{HERE}/*.cs" />
    <Compile Include="{HERE.parent / 'generic_hierarchy_client/Later.cs'}" />
  </ItemGroup>
</Project>
""")
    (work / "Program.cs").write_text("""
using System;
using PalCSharp.Tests;
var child = new InheritedChild<bool, int>(7, 99);
InheritedCell<int, bool> cell = child;
if (cell.ReadThrough() != 7 || cell.Replace(11) != 11 ||
    cell.Snapshot()[0] != 11 || !ReferenceEquals(cell, child) ||
    !ReferenceEquals((InheritedChild<bool, int>)cell, child))
    throw new Exception("inherited/self/base dispatch or identity mismatch");
if (InheritedClients.Closed(8) != 8 || LaterClient.Inherit<int, bool>(12)[0] != 12)
    throw new Exception("closed or later implementation mismatch");
if (ConstructionClients.Run(13) != 13 || new ImplicitLeaf().Read() != 17)
    throw new Exception("constructor-time virtual dispatch or initialization order mismatch");
if (TypeTestClients.Client(1, 2) != 2 || TypeTestClients.DeepClient(3, 4) != 4 ||
    TypeTestClients.IsDeep(new DirectCell<int, bool>(5)) || !TypeTestClients.IsDeep(new DeepCell<bool, int>(6)))
    throw new Exception("runtime type test mismatch");
Slot<int, bool> other = new IntegerCell(7);
TypeTestClients.SetLeaf(other, 8);
TypeTestClients.SetMiddle(other, 9);
if (other.Read() != 9) throw new Exception("failed type test branch mismatch");
if (LaterClient.TypeTests(10, 11, 12) != 12 || TypeTestClients.IsDeep(new ArrayCell<int, bool>(13)))
    throw new Exception("separate-unit type test mismatch");
Console.WriteLine("CLR inherited dispatch, constructor scopes, and identity passed.");
""")
    checked = subprocess.run(
        ["dotnet", "run", "--project", work / "Runtime.csproj", "-v:q"],
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
    if checked.returncode:
        raise SystemExit(checked.stdout)
    print(checked.stdout.strip())
