import Proofs.BlsG2Uncompress.X86ZEntry

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsG1Uncompress.X86_64 (parserAuthority parser_authority_scoped)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
variable {args trail : List Event} {y : Nat × Nat}

open Crypto.X86_64 (DataByte)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open EthLib.Base.ByteOrder (toLE)
variable {z : Element}

theorem HeaderPair.cursor_at (pair : HeaderPair fast base ra rb a b)
    (p : Reached fast base off ra a s) (q : Reached fast base off rb b t) :
    StoreCursor fast base off s t :=
  ⟨p.cursor.pc, q.cursor.pc, p.image, q.image, p.cursor.live, q.cursor.live,
    p.cursor.stack.trans (pair.cursor.stack.trans q.cursor.stack.symm),
    p.cursor.output.trans (pair.cursor.output.trans q.cursor.output.symm)⟩

theorem z_paired (pair : HeaderPair fast base ra rb a b)
    (p : Signed fast base ra a ev s x z) (q : Signed fast base rb b ev t x z)
    (l : ZRoom base ra a) (r : ZRoom base rb b) :
    ∃ e u v, e.length = ev.length + 28 ∧
      Projective fast base ra a e u x z ∧ Projective fast base rb b e v x z := by
  have cursor := pair.cursor_at p.next q.next
  obtain ⟨oneA, zeroA⟩ := l.grants p.next.cursor
  obtain ⟨oneB, zeroB⟩ := r.grants q.next.cursor
  obtain ⟨e, first, second, n, next⟩ := cursor.one .finiteZ pair.ea pair.eb oneA oneB
  have mid : StoreCursor fast base (zeroOffset .finiteZ) (zLow s) (zLow t) := next
  obtain ⟨f, third, fourth, m, _⟩ := mid.zero .finiteZ pair.ea pair.eb zeroA zeroB
  have pathS : LinkedReplay (profileWrapperFamily fast base) ra s (e ++ f) (zDone s) := first.append third
  have pathT : LinkedReplay (profileWrapperFamily fast base) rb t (e ++ f) (zDone t) := second.append fourth
  refine ⟨_, _, _, ?_, p.project l pair.ea pathS, q.project r pair.eb pathT⟩
  rw [List.length_append, List.length_append, n, m]
  rfl

#print axioms HeaderPair.cursor_at
#print axioms z_paired

end Crypto.BlsG2Uncompress.X86_64
