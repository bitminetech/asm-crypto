import Proofs.ChaCha20.X86XorPath
import Proofs.ChaCha20.X86Access

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.Keccak256 (CodeLoaded fetchBytes decodedBytes instructionAt)
open Crypto.ARM64.Imported (DataAccess)

structure LinkedImage (base : Val) (s : Cpu) : Prop where
  block : loaded base s
  wrapper : CodeLoaded (fun addr => UInt8.ofBitVec (s.mem.read addr)) (atByte base xorOffset) xorInstructions

def fetchLinked (base : Val) (s : Cpu) : Option Instr := do
  let expected ← linkedDecode (s.rip - base).toNat
  decodeChunk (fetchBytes (fun addr => UInt8.ofBitVec (s.mem.read addr)) s.rip expected.len)

private theorem decoded_fetch {chunks : List (Array UInt8)} {size off : Nat} {base : Val} {s : Cpu}
    {i : Instr} (image : CodeLoaded (fun a => UInt8.ofBitVec (s.mem.read a)) base chunks)
    (pc : s.rip = atByte base off)
    (decoded : instructionAt (Crypto.Keccak256.decodeSequence decodeChunk Instr.len size 0 chunks) off = some i) :
    decodeChunk (fetchBytes (fun a => UInt8.ofBitVec (s.mem.read a)) s.rip i.len) = some i := by
  unfold instructionAt at decoded
  obtain ⟨sites, dec, lookup⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, i) := Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  obtain ⟨range⟩ := decodedBytes dec present
  rw [pc]
  exact range.fetch_code image

set_option maxRecDepth 8192 in
theorem fetch_linked {base : Val} {s : Cpu} {off : Nat} {i : Instr}
    (image : LinkedImage base s) (pc : s.rip = atByte base off) (fits : off < 2 ^ 64)
    (decoded : linkedDecode off = some i) : fetchLinked base s = some i := by
  have relative : (s.rip - base).toNat = off := by
    rw [pc, atByte, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  unfold fetchLinked
  rw [relative]
  change (linkedDecode off).bind (fun expected =>
    decodeChunk (fetchBytes (fun addr => UInt8.ofBitVec (s.mem.read addr)) s.rip expected.len)) = _
  rw [decoded, Option.bind_some]
  unfold linkedDecode at decoded
  cases first : decodeAt off with
  | some op =>
    rw [first] at decoded
    change some op = some i at decoded
    cases decoded
    exact decoded_fetch image.block pc first
  | none =>
    rw [first] at decoded
    change (if xorOffset ≤ off then instructionAt xorCode (off - xorOffset) else none) = some i at decoded
    split at decoded
    next within =>
      have address : s.rip = atByte (atByte base xorOffset) (off - xorOffset) := by
        rw [pc, atByte_add, Nat.add_sub_of_le within]
      exact decoded_fetch image.wrapper address decoded
    next => contradiction

theorem LinkedPath.executes {base : Val} {s t : Cpu} {code : List Instr}
    (path : LinkedPath base s code t) : execute code s = t := by
  induction path with
  | nil => rfl
  | step _ _ _ _ ih => exact ih

end Crypto.ChaCha20.X86_64
