import Proofs.KzgRecoverCellsAndKzgProofs.X86IndexPaired

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 850000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages.X86_64
open Crypto.Kzg.BatchImages.IndexCheck.X86_64 (test gate resume)
open Crypto.Kzg.BatchImages.IndexCheck (Request)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Kzg.VerifyBlobKzgProofBatch
open Crypto.ChaCha20.X86_64 (execute)

variable {c : Context} {l : Layout} {v : Input} {s t : Cpu}

def Preserved (s t : Cpu) : Prop :=
  t.mem.readSize .q (s.regs.get .rsp) = (spilled s).readSize .q (s.regs.get .rsp) ∧
  ∀ i : Fin 6, let a := s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val))
    t.mem.readSize .q a = (spilled s).readSize .q a

structure Passed (c : Context) (l : Layout) (v : Input) (s t : Cpu) : Prop where
  ready : (Request.recover v).Continue
  pc : t.rip = c.base + 140#64
  kept : Retained l v s t
  saved : Preserved s t
  image : Installed c t

structure Invalid (c : Context) (l : Layout) (v : Input) (s t : Cpu) : Prop where
  ref : reference v = (16,none)
  pc : t.rip = c.base + 1339#64
  status : t.regs.get .rax = 16
  kept : Retained l v s t
  saved : Preserved s t
  image : Installed c t

private theorem preserved_slots
    (mem : byteView t.mem = (byteView (spilled s)).write64 (stack s).child
      (resume (.recover v) s.rip)) : Preserved s t := by
  have eq (b : BitVec 64) (away : ∀ i : Fin 8, 8 ≤ (b + BitVec.ofNat 64 i.val - (-96#64)).toNat) :
      t.mem.readSize .q (s.regs.get .rsp + b) =
        (spilled s).readSize .q (s.regs.get .rsp + b) := by
    have child : (stack s).child = s.regs.get .rsp + (-96#64) := by
      change s.regs.get .rsp - 88#64 - 8#64 = _
      bv_omega
    rw [byteView_read64,mem,child,StackSlots.other _ _ _ _ _ away,byteView_read64]
  constructor
  · have link := eq 0#64 (by decide +kernel)
    rw [BitVec.add_zero] at link
    exact link
  · have away : ∀ j : Fin 6, ∀ i : Fin 8,
        8 ≤ (-48#64 + BitVec.ofNat 64 (8 * (5 - j.val)) + BitVec.ofNat 64 i.val - (-96#64)).toNat := by
      decide +kernel
    intro j
    dsimp only
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact eq _ (away j)

variable {es fs : List Crypto.X86_64.Event}

private theorem tested_eq (s : Cpu) (v : Input) :
    tested s v = execute (test (.recover v)) (inspected s v) := rfl

attribute [local irreducible] beforeCall inspected tested

theorem Checked.preserved (h : Checked c l v s es fs) (d : Launch c l v s) :
    Preserved s (tested s v) := by
  have can : canonical ((inspected s v).rip + Request.ifVerify (.recover v) 2183 1208) = true := by
    rw [h.position]
    change canonical (s.rip + 131#64 + 1208#64) = true
    rw [BitVec.add_assoc]
    rw [d.loaded.pc]; exact d.target
  apply preserved_slots (v := v)
  rw [tested_eq]
  rw [gate _ _ h.prior.live can]
  change byteView (inspected s v).mem = _
  rw [h.memory]
  exact d.prepared.memory

theorem Checked.next (h : Checked c l v s es fs) (d : Launch c l v s) :
    ((Request.recover v).Continue → Passed c l v s (tested s v)) ∧
    (¬ (Request.recover v).Continue → Invalid c l v s (tested s v)) := by
  have saved := h.preserved d
  constructor
  · intro ok
    have eq := h.status.same (q := .recover v) (r := .recover v) (.inl ⟨rfl,ok⟩) ⟨rfl,rfl⟩
    have pos : (tested s v).rip = s.rip + 140#64 := by
      rw [tested_eq]
      have can : canonical ((inspected s v).rip + Request.ifVerify (.recover v) 2183 1208) = true := by
        rw [h.position]
        change canonical (s.rip + 131#64 + 1208#64) = true
        rw [BitVec.add_assoc]
        rw [d.loaded.pc]; exact d.target
      rw [gate _ _ h.prior.live can,eq,if_pos rfl]
      change (inspected s v).rip + 9#64 = _
      rw [h.position]
      change s.rip + 131#64 + 9#64 = _
      rw [BitVec.add_assoc]
      rfl
    rw [d.loaded.pc] at pos
    exact ⟨ok,pos,h.kept,saved,h.installed⟩
  · intro bad
    obtain ⟨pos,ref,rc⟩ := h.route.resolve_left (fun go => bad go.2)
    rw [d.loaded.pc] at pos
    exact ⟨ref,pos,rc,h.kept,saved,h.installed⟩

#print axioms Checked.preserved
#print axioms Checked.next
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
