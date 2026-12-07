import Proofs.BlsFp12Inverse.RISCVNative

namespace Crypto.BlsFp12Inverse.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
theorem multiply_image {origin s : CPU} (pc : s.pc = (anchor origin riscvMulDelta).pc)
    (i : BlsFp6Mul.RISCV64.Image) : i.addr s = (Image.multiply i).address origin := by
  cases i <;> simp only [Image.address, BlsFp6Mul.RISCV64.Image.addr, BlsFp6Mul.RISCV64.anchor, pc]
  all_goals
    rename_i child
    cases child <;> simp only [BlsFp2Mul.RISCV64.Image.addr, BlsFp2Add.RISCV64.Image.addr,
      BlsFp2Sub.RISCV64.Image.addr, BlsFp2MulNr.RISCV64.Image.addr,
      BlsFp2Add.RISCV64.calleeAddr, BlsFp2Sub.RISCV64.calleeAddr]

theorem subtract_image {origin s : CPU} (pc : s.pc = (anchor origin riscvSubDelta).pc)
    (i : BlsFp6Sub.RISCV64.Image) : i.addr s = (Image.subtract i).address origin := by
  cases i <;> simp only [Image.address, BlsFp6Sub.RISCV64.Image.addr, pc,
    BlsFp6Sub.RISCV64.calleeAddr]

theorem negate_image {origin s : CPU} (pc : s.pc = (anchor origin riscvNegDelta).pc)
    (i : BlsFp6Neg.RISCV64.Image) : i.addr s = (Image.negate i).address origin := by
  cases i <;> simp only [Image.address, BlsFp6Neg.RISCV64.Image.addr, pc,
    BlsFp6Neg.RISCV64.calleeAddr]

private theorem nr_address {a b : CPU} (pc : a.pc = b.pc) (i : BlsFp2MulNr.RISCV64.Image) :
    i.addr a = i.addr b := by
  cases i <;> simp only [BlsFp2MulNr.RISCV64.Image.addr, pc]

theorem rotate_image {origin s : CPU} (pc : s.pc = (anchor origin riscvRotateDelta).pc)
    (i : BlsFp6MulV.RISCV64.Image) : i.addr s = (Image.rotate i).address origin := by
  cases i with
  | wrapper => exact pc
  | child i =>
    change i.addr (BlsFp6MulV.RISCV64.child s) =
      i.addr (BlsFp6MulV.RISCV64.child (anchor origin riscvRotateDelta))
    apply nr_address
    rw [BlsFp6MulV.RISCV64.child_pc s (BlsFp6MulV.RISCV64.entered_effect s),
      BlsFp6MulV.RISCV64.child_pc _ (BlsFp6MulV.RISCV64.entered_effect _)]
    simp only [BlsFp6MulV.RISCV64.calleeAddr, pc]

theorem embed_multiply {base : Addr} {c : Invocation base} {child s t : CPU} {events}
    (ctx : Context c s) (pc : child.pc = (anchor c.cpu riscvMulDelta).pc)
    (path : BlsFp6Mul.RISCV64.Path child s events t) :
    Native c s events t ∧ Context c t := by
  induction path with
  | nil => exact ⟨.nil _, ctx⟩
  | @segment curr mid out head rest image first last ih =>
    rw [multiply_image pc image] at first
    obtain ⟨tail, final⟩ := ih (ctx.advance first)
    exact ⟨.append (.segment (i := .multiply image) ctx (by intro x h; cases h) first) tail, final⟩

theorem embed_subtract {base : Addr} {c : Invocation base} {child s t : CPU} {events}
    (ctx : Context c s) (pc : child.pc = (anchor c.cpu riscvSubDelta).pc)
    (path : BlsFp6Sub.RISCV64.Path child s events t) :
    Native c s events t ∧ Context c t := by
  induction path with
  | nil => exact ⟨.nil _, ctx⟩
  | @segment curr mid out head rest image first last ih =>
    rw [subtract_image pc image] at first
    obtain ⟨tail, final⟩ := ih (ctx.advance first)
    exact ⟨.append (.segment (i := .subtract image) ctx (by intro x h; cases h) first) tail, final⟩

theorem embed_negate {base : Addr} {c : Invocation base} {child s t : CPU} {events}
    (ctx : Context c s) (pc : child.pc = (anchor c.cpu riscvNegDelta).pc)
    (path : BlsFp6Neg.RISCV64.Path child s events t) :
    Native c s events t ∧ Context c t := by
  induction path with
  | nil => exact ⟨.nil _, ctx⟩
  | @segment curr mid out head rest image first last ih =>
    rw [negate_image pc image] at first
    obtain ⟨tail, final⟩ := ih (ctx.advance first)
    exact ⟨.append (.segment (i := .negate image) ctx (by intro x h; cases h) first) tail, final⟩

theorem embed_rotate {base : Addr} {c : Invocation base} {child s t : CPU} {events}
    (ctx : Context c s) (pc : child.pc = (anchor c.cpu riscvRotateDelta).pc)
    (path : BlsFp6MulV.RISCV64.Path child s events t) :
    Native c s events t ∧ Context c t := by
  induction path with
  | nil => exact ⟨.nil _, ctx⟩
  | @segment curr mid out head rest image first last ih =>
    rw [rotate_image pc image] at first
    obtain ⟨tail, final⟩ := ih (ctx.advance first)
    exact ⟨.append (.segment (i := .rotate image) ctx (by intro x h; cases h) first) tail, final⟩

end Crypto.BlsFp12Inverse.RISCV64
