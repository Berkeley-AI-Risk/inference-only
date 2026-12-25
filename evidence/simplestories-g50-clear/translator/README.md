# Corrected SV translator

The guarded SimpleStories books use ACL2 8.7 Community Books with a two-line correction to `centaur/sv/vl/svstmt-compile.lisp`. In the assignment translation, the LHS index expressions and RHS use `st.blkst` in place of `svstack`. The supplied patch and the hash checks retain this exact change. [Two-line patch](svstmt-compile.patch) · [Retained translator notice](SVSTM-COMPILE-MIT.txt)

| File identity | SHA-256 |
| --- | --- |
| Stock ACL2 8.7 translator | `264b13524d49ead3427f791f53cdc0b672729636cf5b03790b67ad4a70963735` |
| Corrected translator source | `99f4a19521edf7aa657744c3865bec70f05ffd4135696b7c04f0dc3a6c46486c` |
| Translator certificate loaded by the archived recipient | `da79f66d8b69d0108eff4c24cbb10698051045d684647d37f74b56438fcd680b` |

The [library build recipe](build_corrected_library.sh) copies certified
ACL2 8.7 Community Books to a new directory, applies the patch and checks
the source digest. It rebuilds the eight dependent certificates and
checks library loading. Use a compatible saved ACL2 executable, a built
stock books tree, Perl and Make. Use paths without spaces.

The [guarded CLEAR guide](../README.md) describes the separate steps for
preparing inputs and checking the books. The [service history guide](../../simplestories-g50-history/REPLAY.md)
identifies the translator used with its own recorded inputs.
