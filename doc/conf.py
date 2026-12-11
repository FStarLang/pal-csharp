project = "Proof-oriented C# with palcs"
author = "The pal-csharp contributors"

extensions = ["sphinx.ext.mathjax"]
source_suffix = ".rst"
master_doc = "index"
language = "en"
exclude_patterns = ["_build", ".venv"]
highlight_language = "csharp"
pygments_style = "sphinx"

html_theme = "sphinx_rtd_theme"
html_show_sourcelink = False
latex_documents = [
    ("index", "pal-csharp.tex", project, author, "manual"),
]
