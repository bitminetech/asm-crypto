import Proofs.KzgFft.RISCVArgs
import Proofs.KzgFft.RISCVComposite
import Proofs.BlsG1Neg.RISCV64ActualPrefix

namespace Crypto.Kzg.Fft.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode scalar embedScalar)
open Crypto.BlsG1Neg (copiedMemory)
open Crypto.BlsG1Neg.RISCV64 (copyWord copyIterations copy_iterations)
open Crypto.Poly1305.RISCV64 (execute)
set_option maxRecDepth 18000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

def lead (scale : Bool) := if scale then scaleCopyOps.take 5 else copyOps.take 5
def single := copyWord.map embedScalar
def transfer (scale : Bool) := lead scale ++ (copyIterations 4).map embedScalar

theorem split_copy : copy = lead false ++ single := by decide +kernel
theorem split_scale : scaleCopy = lead true ++ single := by decide +kernel

def dest (s : CPU) (scale : Bool) :=
  ((s.reg (if scale then 23#5 else 24#5)) <<< 5) + s.reg 9#5

def source (s : CPU) (scale : Bool) := if scale then s.reg 2#5 else s.reg 2#5 + 32#64

def saved (r : BitVec 5) := 8 ≤ r.toNat ∧ r.toNat < 28 ∨ r = 2#5

theorem lead_effect (s : CPU) (scale : Bool) :
    let t := runCode (lead scale) s
    t.reg 29#5 = source s scale ∧ t.reg 30#5 = dest s scale ∧ t.reg 7#5 = 4#64 ∧
    t.pc = s.pc + (if scale then 12#64 else 14#64) ∧ t.mem = s.mem ∧
    ∀ r, saved r → t.reg r = s.reg r := by
  cases scale <;>
    simp (config := {decide := true}) [source,dest,lead,copyOps,scaleCopyOps,runCode,Op.step,scalar,
      Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,
      Crypto.RISCV64.memory_put,Crypto.RISCV64.reg_advance,Crypto.RISCV64.pc_advance,
      Crypto.RISCV64.memory_advance,BitVec.add_assoc]
  all_goals
    intro r h
    unfold saved at h
    have h0 : r ≠ 0#5 := by rintro rfl; simp at h
    have h5 : r ≠ 5#5 := by rintro rfl; simp at h
    have h7 : r ≠ 7#5 := by rintro rfl; simp at h
    have hs : r ≠ 29#5 := by rintro rfl; simp at h
    have hd : r ≠ 30#5 := by rintro rfl; simp at h
    simp [h0,h5,h7,hs,hd]

private theorem execute_keeps (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) (r : BitVec 5)
    (safe : ∀ op ∈ ops, op.target ≠ some r) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change (execute tail (op.step s)).reg r = s.reg r
    exact (ih _ (fun i hit => safe i (List.mem_cons_of_mem _ hit))).trans
      (op.keeps_register s r (safe op List.mem_cons_self))

private theorem preserves (s : CPU) (r : BitVec 5) (h : saved r) :
    (execute copyWord s).reg r = s.reg r := by
  apply execute_keeps
  have good : ∀ r : BitVec 5, (decide (8 ≤ r.toNat) && decide (r.toNat < 28) || r == 2#5) →
      copyWord.all (fun op => decide (op.target ≠ some r)) = true := by decide +kernel
  have h' := good r (by simpa [saved] using h)
  simpa using h'

theorem repeated (n : Nat) (s : CPU) (r : BitVec 5) (h : saved r) :
    (execute (copyIterations n) s).reg r = s.reg r := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [copyIterations,Crypto.X25519.Add.RISCV64.execute_append,ih,preserves s r h]

structure Copied (s t : CPU) (scale : Bool) : Prop where
  pc : t.pc = s.pc + (if scale then 30#64 else 32#64)
  stable : ∀ r, saved r → t.reg r = s.reg r
  memory : t.mem = copiedMemory 4 s.mem (source s scale) (dest s scale)

theorem embed_run (xs : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    runCode (xs.map embedScalar) s = execute xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact ih (a.step s)

theorem copy_effect (s : CPU) (scale : Bool) : Copied s (runCode (transfer scale) s) scale := by
  let t := runCode (lead scale) s
  have eq : runCode (transfer scale) s = execute (copyIterations 4) t := by
    unfold transfer runCode
    rw [List.foldl_append]
    exact embed_run _ t
  rw [eq]
  obtain ⟨src,dst,cnt,pc,mem,regs⟩ := lead_effect s scale
  have h := copy_iterations 4 t (by decide) cnt
  constructor
  · rw [h.pc,show t.pc = _ from pc,BitVec.add_assoc]
    cases scale <;> rfl
  · intro r hr
    exact (repeated _ t r hr).trans (regs r hr)
  · rw [h.memory,show t.mem = _ from mem,show t.reg 29#5 = _ from src,show t.reg 30#5 = _ from dst]
end Crypto.Kzg.Fft.RISCV64
