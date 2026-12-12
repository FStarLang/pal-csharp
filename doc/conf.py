import os
import sys

sys.path.insert(0, os.path.abspath("."))
import fstar_pygments
from sphinx.highlighting import lexers

lexers["fstar"] = fstar_pygments.CustomLexer()
lexers["pulse"] = fstar_pygments.PulseLexer()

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
