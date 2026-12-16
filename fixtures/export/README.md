# The first lines of a real export

`xor2_le_4.ndjson` is the first sixty lines of the challenge export of the goal template's `xor2_le_4`, as
`lake env leanexport` writes it, at Lean 4.36.0. It is here so that a reader of an export can be tested on the format
the exporter really writes: a name is a part after the name before it, and a part is a string, or a number written as
`{"num": {"pre": ..., "i": ...}}` — the exporter's own numbering of names is a counter of its own, not the line's.
A reader that assumed a string part or the line's number would pass a made-up export and fail this one.
