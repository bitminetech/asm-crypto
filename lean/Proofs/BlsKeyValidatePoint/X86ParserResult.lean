import Proofs.BlsKeyValidatePoint.X86Parser

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Uncompress.X86_64 (CallerABI CallerPublic CallerResources CallerResult
  callerInput callerOutput callerFrame callerEncoded callerScope caller_all_bounded instructionBound)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private def restrictParser (rights : Authority) (u : Cpu) : Authority :=
  ⟨rights.readable, fun p => rights.writable p ∧ ((callerFrame u).Contains p ∨ (callerOutput u).Contains p),
    rights.executable⟩

private theorem restricted {adx base rights u} (res : CallerResources adx base rights u) :
    CallerResources adx base (restrictParser rights u) u :=
  { res with writeBorrow := fun p h => ⟨res.writeBorrow p h, h⟩ }

theorem parser_public_bytes {adx base rights s u es}
    (static : ParserStatic adx base rights s)
    (entered : ParserEntered base s u)
    (path : LinkedReplay (family adx base) rights s es u)
    (readonly : ∀ p, (callerInput s).Contains p → ¬rights.writable p) :
    callerEncoded u = callerEncoded s := by
  ext i hi
  have hit := caller_region_contains_offset (callerInput s) static.inputValid i hi
  unfold callerEncoded Crypto.BlsG1Uncompress.ARM64.readMemoryBytes
  simp only [Vector.getElem_ofFn, byteView_read, entered.input]
  exact congrArg (fun x => (UInt8.ofBitVec x).toNat) (path.keeps_unwritable _ (readonly _ hit))

structure ParseReturn (adx : Bool) (base : Val) (rights : Authority) (s t : Cpu) (es : List Event) : Prop where
  run : LinkedReplay (family adx base) rights s es t
  result : CallerResult s t
  platform : platformState t = platformState s
  frame : ∀ p, ¬(callerFrame s).Contains p → ¬(callerOutput s).Contains p → t.mem.read p = s.mem.read p

theorem parser_return_pair {adx base ra rb a b}
    (left : CallerResources adx (parserBase base) ra a)
    (right : CallerResources adx (parserBase base) rb b)
    (same : CallerPublic a b) :
    ∃ es x y, ParseReturn adx base ra a x es ∧ ParseReturn adx base rb b y es ∧
      es.length ≤ instructionBound := by
  obtain ⟨es, x, y, xa, yb, count⟩ :=
    caller_all_bounded (restricted left) (restricted right) same
      (idle (callerScope adx (parserBase base) a)) (idle (callerScope adx (parserBase base) b))
  have xrun := idle_replay xa.run
  have yrun := idle_replay yb.run
  refine ⟨es, x, y, ⟨?_, xa.result, xa.platform, ?_⟩, ⟨?_, yb.result, yb.platform, ?_⟩, count⟩
  · exact embed_parser (weaken xrun (fun _ h => h) (fun _ h => h.1) (fun _ h => h))
  · exact fun p frame output => xrun.keeps_unwritable p (fun h => h.2.elim frame output)
  · exact embed_parser (weaken yrun (fun _ h => h) (fun _ h => h.1) (fun _ h => h))
  · exact fun p frame output => yrun.keeps_unwritable p (fun h => h.2.elim frame output)

end Crypto.BlsKeyValidatePoint.X86_64
