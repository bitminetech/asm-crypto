import Proofs.BlsFastAggregateVerifyCached.Write
import Proofs.BlsCoreVerifyPoint.Wire

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.Baseline (Address Region)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.BlsXmd.ARM64 (Same)
open EthLib.Cryptography.Bls.Signatures (DST)

variable {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m n : Arm64.Memory} {keys : KeyTable} {old : Cache}

structure Frame (k : Stack) (m n : Arm64.Memory) : Prop where
  access : Retained m n
  outside : ∀ p, ¬k.full.Contains p → n.cells p = m.cells p

theorem Frame.saved (h : Frame k m n) (v : Space l k msg dst) (c : Contents l msg dst m) :
    Contents l msg dst n := by
  have eq : Same m n l.scratch := fun p x => h.outside p (fun y => v.work p ⟨y,x⟩)
  have word := eq.word v.valid.scratch 0 v.valid.header
  simp only [BlsXmd.ARM64.addr,BitVec.add_zero] at word
  exact ⟨msg.keep c.message (fun p x => h.outside p (fun y => v.message.stack p ⟨y,x⟩)),
    dst.keep c.tag (fun p x => h.outside p (fun y => v.tag.stack p ⟨y,x⟩)),word.trans c.capacity⟩

theorem Frame.preserved (h : Frame k m n) (v : Space l k msg dst)
    (e : l.table.Encoding keys old m) : l.table.Encoding keys old n := by
  have w := v.valid.table
  apply e.keep w
  · exact fun p x => h.outside p (fun y => v.list p ⟨y,x⟩)
  · exact fun p x => h.outside p (fun y => v.cache p ⟨y,w.header_in p x⟩)
  · rintro p ⟨i,hi,x⟩
    exact h.outside p (fun y => v.key i hi p ⟨y,x⟩)
  · intro i hi
    rw [← e.slot _ hi]
    exact w.entry_eq hi fun p x => h.outside p (fun y => v.cache p ⟨y,w.slot_inside hi p x⟩)

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

theorem Frame.wire_eq (h : Frame k m n) (v : Space l k msg dst) :
    BlsCoreVerifyPoint.wire (l.core k) n = BlsCoreVerifyPoint.wire (l.core k) m := by
  apply Vector.ext
  intro i hi
  simp only [BlsCoreVerifyPoint.wire,BlsG2Uncompress.ARM64.readMemoryBytes,Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (h.outside _
    (fun y => v.sig _ ⟨y,caller_region_contains_offset _ v.valid.signature i hi⟩)))

#print axioms Frame.saved
#print axioms Frame.preserved
#print axioms Frame.wire_eq

end Crypto.BlsFastAggregateVerifyCached
