import Proofs.KzgRecoverCellsAndKzgProofs.X86ZeroOps

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear
open X86 Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open Crypto.Baseline (Address)

open Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Clear (repeatByte family writes empty store)
variable {site : Site} {c : Context} {s t : Cpu} {q : Address} {n : Nat}

structure Cursor (site : Site) (c : Context) (q : Address) (n : Nat) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 site.loop
  image : Installed c s
  live : s.ms = none
  df : s.flags.df = false
  zero : s.regs.get .rax = 0#64
  dst : s.regs.get .rdi = q
  count : (s.regs.get .rcx).toNat = n
  fetch : ∀ p, DataByte ⟨false,c.base + BitVec.ofNat 64 site.loop,2⟩ p → canonical p = true ∧ c.auth.executable p
  write : ∀ i < n, canonical (q + BitVec.ofNat 64 i) = true ∧ c.auth.writable (q + BitVec.ofNat 64 i)

theorem Cursor.nz (h : Cursor site c q (n+1) s) : s.regs.get .rcx ≠ 0#64 := by
  intro eq
  have count := h.count
  rw [eq] at count
  simp at count

theorem Cursor.step (h : Cursor site c q (n+1) s) :
    Path c s [(c.base + BitVec.ofNat 64 site.loop,repeatByte,[⟨true,q,1⟩])] (X86.step repeatByte s) := by
  have w : writes s = [⟨true,q,1⟩] := by rw [writes,if_neg h.nz,h.dst]
  rw [← h.pc,← w]
  apply replay h.pc h.image h.live
  constructor
  · rw [h.pc]; exact h.fetch
  · rw [w]
    intro a hit p member
    rw [List.mem_singleton] at hit
    subst a
    obtain ⟨i,hi,rfl⟩ := member
    change i < 1 at hi
    exact h.write i (by omega)

theorem Cursor.advance (h : Cursor site c q (n+1) s) :
    Cursor site c (q + 1#64) n (X86.step repeatByte s) := by
  have code := h.step.keeps_code c.text h.image
  rw [store s h.live h.nz] at code ⊢
  refine ⟨h.pc,code,h.live,h.df,?_,?_,?_,h.fetch,?_⟩
  · simp (config := {decide := true}) [Regs.get_set_ne,h.zero]
  · simp (config := {decide := true}) [Regs.get_set_ne,h.df,h.dst]
  · simp [BitVec.toNat_sub,h.count]
    have := (s.regs.get .rcx).isLt
    have := h.count
    omega
  · intro i lt
    have w := h.write (1 + i) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at w
    exact w

theorem Cursor.effect (h : Cursor site c q (n+1) s) :
    Transform.Keep s (X86.step repeatByte s) ∧
    Crypto.Kzg.VerifyCellKzgProofBatch.Totals.Clear q 1 (byteView s.mem) (byteView (X86.step repeatByte s).mem) := by
  rw [store s h.live h.nz]
  constructor
  · simp (config := {decide := true}) [Transform.Keep,Regs.get_set_ne]
  · have eq : byteView (s.mem.writeSize .b (s.regs.get .rdi) (s.regs.get .rax)) =
        (byteView s.mem).write8 q 0 := by
      simp [h.dst,h.zero,Mem.writeSize,Mem.writeN,Size.bytes,byteView_write]
    dsimp only
    rw [eq]
    constructor
    · intro i lt
      have : i = 0 := by omega
      simp [this]
    · intro p miss
      exact Crypto.ARM64.Imported.cells_write8_outside _ _ _ _ (by
        intro same
        rw [same,BitVec.sub_self] at miss
        exact (by decide : ¬1 ≤ (0#64).toNat) miss)

#print axioms Cursor.nz
#print axioms Cursor.step
#print axioms Cursor.advance
#print axioms Cursor.effect
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear
