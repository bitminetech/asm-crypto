import Proofs.BlsG2Uncompress.X86ParserProfile

set_option maxRecDepth 25000
set_option maxHeartbeats 540000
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
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

variable {high : Bool} {u v : Cpu} {ev : List Event}


def Preserved (r : Authority) (s t : Cpu) :=
  ∀ p, ¬r.writable p → t.mem.read p = s.mem.read p

theorem preserved {ι : Type} {family : Family ι} (path : LinkedReplay family ra s ev t) :
    Preserved ra s t := path.keeps_unwritable

theorem Preserved.refl (ra : Authority) (s : Cpu) : Preserved ra s s := fun _ _ => rfl

theorem Preserved.trans (h : Preserved ra a b) (k : Preserved ra b t) : Preserved ra a t :=
  fun p hit => (k p hit).trans (h p hit)

def Frozen (r : Authority) (region : Region) : Prop := ∀ p, region.Contains p → ¬r.writable p

theorem Preserved.code {bytes : List (Array UInt8)} (h : Preserved ra s t)
    (valid : (Region.mk base (Crypto.Keccak256.byteLength bytes)).Valid)
    (frozen : Frozen ra (Region.mk base (Crypto.Keccak256.byteLength bytes)))
    (image : Crypto.X86_64.FieldReplay.loaded bytes base s) :
    Crypto.X86_64.FieldReplay.loaded bytes base t := by
  intro j hj
  exact (congrArg UInt8.ofBitVec (h _ (frozen _
    (Crypto.ARM64.Imported.caller_region_contains_offset _ valid j hj)))).trans (image j hj)

theorem Preserved.word (h : Preserved ra s t) (area : Region) (valid : area.Valid)
    (frozen : Frozen ra area) (off : Nat) (fits : off + 8 ≤ area.bytes) :
    t.mem.readSize .q (area.base + BitVec.ofNat 64 off) = s.mem.readSize .q (area.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (frozen _ (Crypto.ARM64.Imported.caller_region_contains_offset _ valid _
    (by change j < 8 at hj; omega)))

theorem Preserved.limbs (h : Preserved ra s t) (area : Region) (valid : area.Valid)
    (frozen : Frozen ra area) (fits : 48 ≤ area.bytes) :
    readLimbs t.mem area.base = readLimbs s.mem area.base := by
  have w := h.word area valid frozen
  have first := w 0 (by omega)
  simp only [BitVec.add_zero] at first
  unfold readLimbs
  rw [first, w 8 (by omega), w 16 (by omega), w 24 (by omega), w 32 (by omega), w 40 (by omega)]

def parserSlots (origin : Cpu) (high : Bool) : Cpu :=
  let sp := origin.regs.get .rsp
  {origin with regs := ((origin.regs.set .rsp (sp - 8#64)).set .rdi
    (sp + (if high then 288#64 else 336#64))).set .rsi (sp + (if high then 48#64 else 0#64))}

theorem ParserEntry.slots (h : ParserEntry fast base high a t) :
    t.regs.get .rsp = (parserSlots a high).regs.get .rsp ∧
    t.regs.get .rdi = (parserSlots a high).regs.get .rdi ∧
    t.regs.get .rsi = (parserSlots a high).regs.get .rsi := by
  simp (config := {decide := true}) [parserSlots, Regs.get_set_ne, h.stack, h.first, h.second]

#print axioms preserved
#print axioms Preserved.refl
#print axioms Preserved.trans
#print axioms Preserved.code
#print axioms Preserved.word
#print axioms Preserved.limbs
#print axioms ParserEntry.slots

end Crypto.BlsG2Uncompress.X86_64
