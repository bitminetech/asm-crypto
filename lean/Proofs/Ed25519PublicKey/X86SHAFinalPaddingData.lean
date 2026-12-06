import Proofs.Ed25519PublicKey.X86CallerSHAZeroPad

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (store64_outside)

private theorem zeroPrefix_keepsReg (s : Cpu) (input : SeedZeroInput s) (r : GPR) (notIndex : r ≠ .rcx)
    (n : Nat) (limit : n ≤ 95) : (zeroPrefix s n).regs.get r = s.regs.get r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let before := zeroPrefix s n
    have prev := zeroPrefix_effect s input n (by omega)
    have small : (before.regs.get .rcx).toNat < 128 := by
      rw [show before.regs.get .rcx = _ from prev.index, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 33 + n < 2 ^ 64)]
      omega
    have site : canonical before.rip = true := by rw [show before.rip = _ from prev.pc]; exact input.head
    have exit : canonical (before.rip + 19#64) = true := by rw [show before.rip = _ from prev.pc]; exact input.tail
    exact (zeroIteration_keepsReg before prev.live small site exit r notIndex).trans (ih (by omega))

theorem zeroFinished_keepsReg (s : Cpu) (input : SeedZeroInput s) (r : GPR) (notIndex : r ≠ .rcx) :
    (zeroFinished s).regs.get r = s.regs.get r := by
  let before := zeroPrefix s 95
  have cursor := zeroPrefix_effect s input 95 (by decide)
  have test := zeroTest_effect before cursor.live (by rw [show before.rip = _ from cursor.pc]; exact input.tail)
  rw [show (zeroFinished s).regs = _ from test.regs]
  exact zeroPrefix_keepsReg s input r notIndex 95 (by decide)

private theorem bufferDelta (base a b : Val) :
    base + a - (base + b) = a - b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    base + a = a + base := BitVec.add_comm _ _
    _ = ((a - b) + b) + base := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

set_option maxRecDepth 8192 in
theorem finalPadded_count {s : Cpu} {base auth seed} (entry : CallerSHAZeroPad base auth s seed) :
    (finalPadded s).mem.readSize .q ((finalPadded s).regs.get .rbx + 64#64) = 32#64 := by
  let saved := finalSaved s
  let marked := finalMarked s
  let addr := saved.regs.get .rdi + 64#64
  have same : (finalPadded s).regs.get .rbx = saved.regs.get .rdi :=
    (zeroFinished_keepsReg marked entry.zeroes.input .rbx (by decide)).trans entry.view.ctx
  rw [same, ← entry.marker.seedBytes.count]
  apply Mem.readN_congr
  intro j fit
  let p := addr + BitVec.ofNat 64 j
  have bound : j < 8 := fit
  have distance (k : Nat) : p - (saved.regs.get .rdi + BitVec.ofNat 64 k) =
      64#64 + BitVec.ofNat 64 j - BitVec.ofNat 64 k := by
    change saved.regs.get .rdi + 64#64 + BitVec.ofNat 64 j - (saved.regs.get .rdi + _) = _
    rw [BitVec.add_assoc, bufferDelta]
  have outside : 128 ≤ (p - marked.regs.get .r12).toNat := by
    rw [entry.view.buffer, distance 72]
    exact (show ∀ j : Fin 8, 128 ≤ (64#64 + BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) ⟨j, bound⟩
  have cleared := (zeroFinished_effect marked entry.zeroes.input).2.2 p (.inr outside)
  have marker : marked.mem.read p = saved.mem.read p := by
    rw [entry.view.mem]
    apply Mem.read_write_ne
    intro equal
    have delta := congrArg (fun addr : Val => addr - (saved.regs.get .rdi + 104#64)) equal
    change p - (saved.regs.get .rdi + 104#64) = (saved.regs.get .rdi + 104#64) - (saved.regs.get .rdi + 104#64) at delta
    rw [distance 104, BitVec.sub_self] at delta
    exact (show ∀ j : Fin 8, 64#64 + BitVec.ofNat 64 j.val - 104#64 ≠ 0#64 by decide +kernel) ⟨j, bound⟩ delta
  exact cleared.trans marker

end Crypto.Ed25519.PublicKey.X86_64
