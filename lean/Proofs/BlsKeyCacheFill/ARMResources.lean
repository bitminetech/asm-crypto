import Proofs.BlsKeyCacheFill.ARMValidate
import Proofs.BlsKeyCacheFill.ARMScanTrace
import Proofs.BlsKeyCacheFill.ARMStoreTrace
import Proofs.BlsKeyCacheFill.ARMEntryTrace

namespace Crypto.BlsKeyCacheFill.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded caller_region_write caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents writeWords_canRead)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

set_option maxRecDepth 19000
set_option maxHeartbeats 3600000

structure Resources (s : State) : Prop where
  live : s.status = .Running
  aligned : s.spAligned = true
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  good : (layoutAt s).Good
  valid : (request s).Valid
  apart : Apart (request s) (layoutAt s).area
  code : (wrapper s.pc).CodeLoaded s.mem
  validation : ∀ i, (request s).active i → ValidationImage s.pc (keyView s i)
  separate : ∀ i, (request s).active i → ∀ p, validateShared s.pc (keyView s i) p → ¬(request s).writable p
  stackRead : ∀ p, (layoutAt s).area.Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (layoutAt s).area.Contains p → s.mem.canWrite p 1 = true
  inputRead : ∀ p, (request s).readable p → s.mem.canRead p 1 = true
  entryRead : ∀ p, (request s).writable p → s.mem.canRead p 1 = true
  entryWrite : ∀ p, (request s).writable p → s.mem.canWrite p 1 = true

structure Public (a b : State) : Prop where
  pc : a.pc = b.pc
  stack : a.sp = b.sp
  layout : request a = request b
  inputs : SameInputs (request a) a.mem b.mem
  link : a.readReg64 .lr = b.readReg64 .lr

variable {s b t x : State} {i : Nat}

theorem Resources.space (r : Resources s) (hi : (request s).active i) :
    Space (request s) i (layoutAt s) := ⟨r.valid,hi,r.good,r.apart⟩

theorem Resources.entry (r : Resources s) : EntryAccess s := by
  have g := r.good
  have aligned := r.aligned
  have fa := BlsG1Double.ARM64.aligned_sub s.sp 96#64 (beq_iff_eq.mp aligned) (by decide)
  have fit : (layoutAt s).bytes - (layoutAt s).saved + (layoutAt s).saved ≤ (layoutAt s).bytes := by
    change 2880 - 96 + 96 ≤ 2880;decide
  have w (i : Fin 12) :
      s.mem.canWrite (s.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have bound : 8 * i.val + 8 ≤ (layoutAt s).savedArea.bytes := by change _ ≤ 96;omega
    have ok := caller_region_write _ _ (g.extent _ _ fit)
      (fun x hit => r.stackWrite x (g.inside _ _ fit x hit)) _ _ bound
    change s.mem.canWrite ((layoutAt s).savedArea.base + _) 8 = true at ok
    rw [g.saved_eq] at ok
    exact ok
  refine ⟨aligned,fa,w,?_,?_,?_⟩
  · have h := caller_region_read s.mem _ r.valid.firstValid
      (fun p a => r.inputRead p (.inl (.inl a))) 0 8 (by exact le_rfl)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact writeWords_canRead _ _ _ _ _ _ h
  · have h := caller_region_read s.mem _ r.valid.countValid
      (fun p a => r.inputRead p (.inl (.inr (.inl a)))) 0 8 (by exact le_rfl)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact writeWords_canRead _ _ _ _ _ _ h
  · have h := caller_region_read s.mem _ r.valid.header_valid
      (fun p a => r.inputRead p (.inl (.inr (.inr a)))) 24 8 (by exact le_rfl)
    exact writeWords_canRead _ _ _ _ _ _ h

theorem Resources.saved_read (r : Resources s) (j : Fin 12) :
    s.mem.canRead (s.sp-96#64 + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have h := caller_region_read _ _ (save_valid r.good)
    (fun p hit => r.stackRead p (saved_inside r.good p hit)) (8*j.val) 8 (by change _ ≤ 96;omega)
  rw [r.good.saved_eq] at h
  exact h

structure Reached (s t : State) : Prop where
  path : ∃ e, LinkedExecution (imageAt s.pc) s e t

theorem Reached.next (a : Reached s t) {e} (run : LinkedExecution (imageAt s.pc) t e x) :
    Reached s x := ⟨⟨_,a.path.choose_spec.append run⟩⟩

theorem Reached.code (a : Reached s t) (r : Resources s) : (wrapper s.pc).CodeLoaded t.mem :=
  a.path.choose_spec.keeps_code r.code

theorem Reached.read (a : Reached s t) (r : Resources s) (hi : (request s).active i) :
    ReadAt t (request s) i := by
  have k := a.path.choose_spec
  have hdr := caller_region_read s.mem _ r.valid.header_valid
    (fun p h => r.inputRead p (.inl (.inr (.inr h))))
  have entry := caller_region_read s.mem _ (r.valid.slot_valid hi)
    (fun p h => r.entryRead p ⟨i,hi,h⟩)
  have input := caller_region_read s.mem _ (r.valid.input_valid hi)
    (fun p h => r.inputRead p (.inr ⟨i,hi,h⟩))
  refine ⟨keeps_read k _ _ (hdr 8 8 (by change 8+8 ≤ 32;decide)),
    keeps_read k _ _ (hdr 16 8 (by change 16+8 ≤ 32;decide)),?_,?_,?_⟩
  · have h := entry 0 8 (by change 0+8 ≤ 152;decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact keeps_read k _ _ h
  · intro j hj
    rw [BitVec.add_assoc,←show BitVec.ofNat 64 8 = 8#64 from rfl,←BitVec.ofNat_add]
    exact keeps_read k _ _ (entry _ 8 (by change _ ≤ 152;omega))
  · exact fun j hj => keeps_read k _ _ (input _ 8 (by change _ ≤ 48;omega))

theorem Reached.store (a : Reached s t) (r : Resources s) (hi : (request s).active i) :
    Access (request s) i (layoutAt s) t.mem := by
  have k := a.path.choose_spec
  have entries := caller_region_write s.mem _ (r.valid.slot_valid hi)
    (fun p h => r.entryWrite p ⟨i,hi,h⟩)
  have input := (a.read r hi).input
  have temp := caller_region_read s.mem _ (point_valid r.good)
    (fun p h => r.stackRead p (r.good.acc_inside p h))
  refine ⟨?_,⟨fun j => input _ j.isLt,?_⟩,⟨?_,?_⟩⟩
  · have h := entries 0 8 (by change 0+8 ≤ 152;decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact keeps_write k _ _ h
  · intro j
    rw [BitVec.add_assoc,←show BitVec.ofNat 64 8 = 8#64 from rfl,←BitVec.ofNat_add]
    exact keeps_write k _ _ (entries _ 8 (by change _ ≤ 152;omega))
  · exact fun j => keeps_read k _ _ (temp (8*j.val) 8 (by change _ ≤ 144;omega))
  · intro j
    rw [BitVec.add_assoc,←show BitVec.ofNat 64 56 = 56#64 from rfl,←BitVec.ofNat_add]
    exact keeps_write k _ _ (entries _ 8 (by change _ ≤ 152;omega))

end Crypto.BlsKeyCacheFill.ARM64
