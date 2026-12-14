import Proofs.BlsFp6MulStandard.RISCVNative
import Proofs.BlsFp12Inverse.RISCVNative

namespace Crypto.BlsFp12Inverse.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
theorem multiply_image {origin s : CPU} (pc : s.pc = (anchor origin riscvMulDelta).pc)
    (i : BlsFp6MulStandard.RISCV64.Image) : i.address s = (Image.multiply i).address origin := by
  cases i <;> simp only [Image.address, BlsFp6MulStandard.RISCV64.Image.address, BlsFp6MulStandard.RISCV64.anchor, pc]
  all_goals
    rename_i child
    cases child <;> simp only [BlsFp2MulStandard.RISCV64.Image.addr,
      BlsFp2AddStandard.RISCV64.ImageId.addr, BlsFp2SubStandard.RISCV64.ImageId.addr,
      BlsFp2MulNrStandard.RISCV64.ImageId.addr, pc]

theorem subtract_image {origin s : CPU} (pc : s.pc = (anchor origin riscvSubDelta).pc)
    (i : BlsFp6SubStandard.RISCV64.ImageId) : i.addr s = (Image.subtract i).address origin := by
  cases i <;> simp only [Image.address, BlsFp6SubStandard.RISCV64.ImageId.addr, pc]

theorem negate_image {origin s : CPU} (pc : s.pc = (anchor origin riscvNegDelta).pc)
    (i : BlsFp6NegStandard.RISCV64.Image) : i.addr s = (Image.negate i).address origin := by
  cases i <;> simp only [Image.address, BlsFp6NegStandard.RISCV64.Image.addr, pc,
    BlsFp6NegStandard.RISCV64.calleeAddr]

private theorem nr_address {a b : CPU} (pc : a.pc = b.pc) (i : BlsFp2MulNrStandard.RISCV64.ImageId) :
    i.addr a = i.addr b := by
  cases i <;> simp only [BlsFp2MulNrStandard.RISCV64.ImageId.addr, pc]

theorem rotate_image {origin s : CPU} (pc : s.pc = (anchor origin riscvRotateDelta).pc)
    (i : BlsFp6MulVStandard.RISCV64.Image) : i.addr s = (Image.rotate i).address origin := by
  cases i with
  | wrapper => exact pc
  | child i =>
    change i.addr (BlsFp6MulVStandard.RISCV64.child s) =
      i.addr (rotateAnchor origin)
    apply nr_address
    rw [BlsFp6MulVStandard.RISCV64.child_pc s (BlsFp6MulVStandard.RISCV64.entered_effect s)]
    rw [BlsFp6MulVStandard.RISCV64.calleeAddr, pc]
    rfl

theorem embed_multiply {base target : Addr} {c : Invocation base}
    {child : BlsFp6MulStandard.RISCV64.Invocation target} {s t : CPU} {events}
    (ctx : Context c s) (pc : child.cpu.pc = (anchor c.cpu riscvMulDelta).pc)
    (path : BlsFp6MulStandard.RISCV64.Native child s events t) :
    Native c s events t ∧ Context c t := by
  induction path with
  | nil => exact ⟨.nil _, ctx⟩
  | @segment image curr out head entry first =>
    rw [multiply_image pc image] at first
    exact ⟨.segment (i := .multiply image) ctx (by intro x h; cases h) first, ctx.advance first⟩
  | append _ _ ih rest =>
    obtain ⟨head, here⟩ := ih ctx
    obtain ⟨tail, final⟩ := rest here
    exact ⟨.append head tail, final⟩

theorem embed_subtract {base : Addr} {c : Invocation base} {child s t : CPU} {events}
    (ctx : Context c s) (pc : child.pc = (anchor c.cpu riscvSubDelta).pc)
    (path : BlsFp6SubStandard.RISCV64.Path child s events t) :
    Native c s events t ∧ Context c t := by
  induction path with
  | nil => exact ⟨.nil _, ctx⟩
  | @segment curr mid out head rest image first last ih =>
    rw [subtract_image pc image] at first
    obtain ⟨tail, final⟩ := ih (ctx.advance first)
    exact ⟨.append (.segment (i := .subtract image) ctx (by intro x h; cases h) first) tail, final⟩

theorem embed_negate {base : Addr} {c : Invocation base} {child s t : CPU} {events}
    (ctx : Context c s) (pc : child.pc = (anchor c.cpu riscvNegDelta).pc)
    (path : BlsFp6NegStandard.RISCV64.Path child s events t) :
    Native c s events t ∧ Context c t := by
  induction path with
  | nil => exact ⟨.nil _, ctx⟩
  | @segment curr mid out head rest image first last ih =>
    rw [negate_image pc image] at first
    obtain ⟨tail, final⟩ := ih (ctx.advance first)
    exact ⟨.append (.segment (i := .negate image) ctx (by intro x h; cases h) first) tail, final⟩

theorem embed_rotate {base : Addr} {c : Invocation base} {child s t : CPU} {events}
    (ctx : Context c s) (pc : child.pc = (anchor c.cpu riscvRotateDelta).pc)
    (path : BlsFp6MulVStandard.RISCV64.Path child s events t) :
    Native c s events t ∧ Context c t := by
  induction path with
  | nil => exact ⟨.nil _, ctx⟩
  | @segment curr mid out head rest image first last ih =>
    rw [rotate_image pc image] at first
    obtain ⟨tail, final⟩ := ih (ctx.advance first)
    exact ⟨.append (.segment (i := .rotate image) ctx (by intro x h; cases h) first) tail, final⟩

end Crypto.BlsFp12Inverse.RISCV64
