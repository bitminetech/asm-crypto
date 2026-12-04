import Proofs.AES128GHASH.RISCV64.ISA
import Proofs.RISCV64.SailChunkFetch

open AES128GHASH.Image

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Keccak256 (CodeLoaded DecodedBytes byteLength decodeSequence instructionAt decodedBytes fetchBytes)
open Crypto.ARM64.Imported (address_delta)

def imageBytes : List (Array UInt8) := riscv64.map Prod.snd

def loaded (base : Addr) (s : CPU) : Prop :=
  CodeLoaded (fun addr => UInt8.ofBitVec (s.mem.read8 addr)) base imageBytes

def decodeAt (off : Nat) : Option GhashOp :=
  instructionAt (decodeSequence decodeGhash GhashOp.width (byteLength imageBytes) 0 imageBytes) off

def fetch (base : Addr) (s : CPU) : Option GhashOp := do
  let instruction ← decodeAt (s.pc - base).toNat
  decodeGhash (fetchBytes (fun addr => UInt8.ofBitVec (s.mem.read8 addr)) s.pc instruction.width)

theorem declared_site {off : Nat} {op : GhashOp} (parsed : decodeAt off = some op) :
    Nonempty (DecodedBytes decodeGhash GhashOp.width imageBytes 0 off op) := by
  unfold decodeAt instructionAt at parsed
  obtain ⟨sites, scanned, lookup⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨entry, picked, exactOp⟩ := Option.bind_eq_some_iff.mp lookup
  have site : entry = (off, op) :=
    Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
  have present := List.mem_of_find?_eq_some picked
  rw [site] at present
  exact decodedBytes scanned present

theorem fetch_loaded {base : Addr} {s : CPU} {off : Nat} {op : GhashOp}
    (code : loaded base s) (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2 ^ 64) (parsed : decodeAt off = some op) : fetch base s = some op := by
  have relative : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  obtain ⟨site⟩ := declared_site parsed
  unfold fetch
  rw [relative]
  change (decodeAt off).bind (fun expect =>
    decodeGhash (fetchBytes (fun addr => UInt8.ofBitVec (s.mem.read8 addr)) s.pc expect.width)) = _
  rw [parsed, Option.bind_some, pc]
  exact site.fetch_code code

inductive Replay (base : Addr) : CPU → List GhashOp → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Replay base s [] [] s
  | step {s out : CPU} {op : GhashOp} {code : List GhashOp} {events : List (List Access)}
      (fetched : fetch base s = some op)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (later : Replay base (op.step s) code events out) :
      Replay base s (op :: code) (op.accesses s :: events) out

theorem Replay.append {base : Addr} {s middle out : CPU} {a b : List GhashOp}
    {left right : List (List Access)} (first : Replay base s a left middle)
    (second : Replay base middle b right out) :
    Replay base s (a ++ b) (left ++ right) out := by
  induction first with
  | nil => exact second
  | step fetched grants _ ih => exact .step fetched grants (ih second)

theorem Replay.count {base : Addr} {s out : CPU} {code : List GhashOp} {events : List (List Access)}
    (replay : Replay base s code events out) : events.length = code.length := by
  induction replay with
  | nil => rfl
  | step _ _ _ ih => exact congrArg (· + 1) ih

#print axioms fetch_loaded
end AES128GHASH.RV64
