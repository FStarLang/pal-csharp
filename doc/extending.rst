Extending palcs with F* and Pulse
=================================

palcs has built-in models for integers, arrays, lists, and objects. When a
program needs a concept palcs doesn't know, such as an association list, a
protocol, or an external system, define the concept in F* or Pulse and give it
a C# name. The translator does not interpret these definitions. It copies the
F* names you supply into the generated code, and F* checks the result like
any other generated code.

This chapter shows the three steps with two small, verified tests:

* include an F* or Pulse module;
* name its types and functions in C#, so contracts can use them;
* bind C# code that palcs cannot check to a verified Pulse model.

:doc:`ghost` covers the fourth step, calling F* lemmas, under "Lemmas in your
own F*". :doc:`worked-petstore` combines all four.

Include a module
----------------

An assembly attribute adds an F* module to the translation:

.. code-block:: csharp

   [assembly: IncludePulseFile("Lines.fst")]       // a file beside the C# source
   [assembly: IncludePulse("UserAssoc", """
   module UserAssoc
   ...
   """)]                                           // a module written inline

Prefer ``IncludePulseFile`` for anything larger than a few lines: the module
is then an ordinary ``.fst`` file that you can develop with F*'s editor
support. The inline form keeps a small test in one file. palcs checks an
included module along with the generated modules, and translated code
refers to its definitions by module name.

Name an F* type and its functions
---------------------------------

``test/user_spec_type`` defines association lists in F*:

.. literalinclude:: ../test/user_spec_type/SpecAssoc.cs
   :language: fstar
   :lines: 15-43

``[SpecType]`` declares a C# type that stands for the F* type, and
``[SpecOp]`` maps each member to an F* function. The receiver of an instance
member becomes the first argument:

.. literalinclude:: ../test/user_spec_type/SpecAssoc.cs
   :language: csharp
   :lines: 69-88

The members exist only for contracts and throw if called at run time.
``[SpecCtor]`` names the F* constructors in the same way (lines 102–120 of
the file). With these declarations, a C# class can use the F* type as its
``[Model]`` (see :doc:`objects`), and its methods can be specified with the
F* functions. This recursive update is checked against ``UserAssoc.set``:

.. literalinclude:: ../test/user_spec_type/Assocs.cs
   :language: csharp
   :lines: 46-60
   :dedent: 4

The same attributes work for a predicate or function defined in F* that
returns ``bool`` or ``SpecInt``: write a ``[Spec]`` method whose
``[PulseBody]`` is the F* application, for example
``[Spec, PulseBody("PetStoreModel.inv $(d)")]``. When the result is an
``SlProp``, as for an ownership predicate defined in Pulse, use a
``[SpecOp]`` returning ``SlProp`` (see :doc:`ghost`).

Bind external code to a verified model
--------------------------------------

Some code cannot be translated: a SQL statement, a system call, or a library
palcs has no model of. ``[Implements]`` connects such a method to a Pulse
function that models it. From ``test/implements_binder/ImplementsBinder.cs``:

.. literalinclude:: ../test/implements_binder/ImplementsBinder.cs
   :language: csharp
   :lines: 3-51

Both C# functions get verified translations. The translation of ``Bump``
ignores its C# body and calls the model:

.. code-block:: pulse

   fn func_Counter_Bump (var_x: I32.t)
     requires pure (((0 <= (I32.v var_x)) /\ ((I32.v var_x) < 1000)))
     returns  var_result: I32.t
     ensures  pure ((((0 <= (I32.v var_x)) /\ ((I32.v var_x) < 1000))) ==>
                   (((I32.v var_result) == ((I32.v var_x) + 1))))
   {
     CounterModel.bump var_x
   }

So F* checks that the model function satisfies ``Bump``'s C# contract, and
``BumpTwice`` is verified using only that contract. What remains is a trust
assumption: at run time, ``External.Increment`` must behave as
``CounterModel.bump`` does. palcs reports this for every such method:

.. code-block:: text

   ImplementsBinder.cs(38,23): warning PALCS0904: `Counter_Bump`'s contract is
   proved of its `[Implements]` Pulse; its C# body is trusted to behave the same way.

The ``#pragma`` in the test only keeps the IDE build quiet; the palcs run
still reports the warning. Treat the list of ``PALCS0904`` warnings as the
trusted interface of your program, and keep each binder small, ideally one
call to the external system.

``[assembly: TranslateAnnotatedOnly]`` tells palcs to translate only members
with PAL annotations. ``External`` uses no annotations, so it is ordinary,
untranslated C#.

Guidelines
----------

* Keep the C# side thin, with one attribute per F* name, and put the
  definitions and proofs in F*.
* Define models in F*, not in ``[PulseBody]`` strings, so they can be
  checked and reused.
* Prefer a verified Pulse model plus ``[Implements]`` to an unchecked
  assumption. The model then fixes exactly what the trusted code must do.
* Build small: these tests are tens of lines, and :doc:`worked-petstore` is
  the same pattern at application scale.
