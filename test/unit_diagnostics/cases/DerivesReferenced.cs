// EXPECT: PALCS0759
// REFERENCES: lib
// R36.7. Only source-declared abstract hierarchy bases admit later-unit subclasses.
using PalLang;

namespace PalCSharp.Tests;

public sealed class LaterConcreteModel : ConcreteModel
{
}
