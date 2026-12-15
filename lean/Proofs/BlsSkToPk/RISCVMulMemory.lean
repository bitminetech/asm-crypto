import Proofs.BlsSkToPk.RISCVMulEntry

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Mul.Standard.RISCV64 (EntryStackRights entryStack EntryInputs)
open Crypto.BlsG1Double (pointRegion)
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

variable {s t : CPU}

theorem keep_read {events} {entry : CPU} (p : Replay (imagesAt entry) s events t)
    (a : Addr) (read : s.mem.canRead a 1 = true) : t.mem.canRead a 1 = true := by
  have right : (Access.read a .byte).permitted s.mem = true := by
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using read
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using p.keeps_access _ right

theorem keep_write {events} {entry : CPU} (p : Replay (imagesAt entry) s events t)
    (a : Addr) (write : s.mem.canWrite a 1 = true) : t.mem.canWrite a 1 = true := by
  simpa only [Arm64.Memory.canWrite,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm p.keeps_permissions]
    using write

theorem AtMul.stack_eq (h : AtMul s t) : entryStack t = (layoutAt s).part 0 2048 := by
  rw [entryStack,h.stack]
  exact (layoutAt s).callee_eq.symm

theorem AtMul.outside (h : AtMul s t) (good : (layoutAt s).Good) (p : Addr)
    (away : ¬(layoutAt s).area.Contains p) : t.mem.cells p = s.mem.cells p := by
  have first : Launched s.pc s (launched s) := launch_effect s.pc s rfl
  have fit : 2048 + 320 ≤ (layoutAt s).bytes := by change _ ≤ 2480;decide
  exact (h.memory.frame p (fun x => away (good.inside _ _ fit p x))).trans (first.outside good p away)

theorem mul_memory {e} (h : AtMul s t) (good : (layoutAt s).Good)
    (run : Replay (imagesAt s) s e t)
    (read : ∀ p, (layoutAt s).area.Contains p → s.mem.canRead p 1 = true)
    (write : ∀ p, (layoutAt s).area.Contains p → s.mem.canWrite p 1 = true)
    (aligned : (s.reg 2#5).toNat % 16 = 0) :
    EntryStackRights t ∧ EntryInputs t ∧ (t.reg 2#5).toNat % 16 = 0 := by
  have a : 0+2048 ≤ (layoutAt s).bytes := by change _ ≤ 2480;decide
  have b : 2080+144 ≤ (layoutAt s).bytes := by change _ ≤ 2480;decide
  have c : 2048+32 ≤ (layoutAt s).bytes := by change _ ≤ 2480;decide
  have point : pointRegion (t.reg 10#5) = (layoutAt s).part 2080 144 := by
    rw [pointRegion,h.point]; exact (layoutAt s).source_eq.symm
  have scalar : (⟨t.reg 11#5,32⟩ : Crypto.Baseline.Region) = (layoutAt s).part 2048 32 := by
    rw [h.scalar]; exact (layoutAt s).scalar_eq.symm
  have low : (layoutAt s).low.toNat % 16 = 0 := by
    change (s.reg 2#5 - 432#64).toNat % 16 = 0
    have room : 2480 ≤ (s.reg 2#5).toNat := good.room
    rw [BitVec.toNat_sub_of_le (by bv_omega)]
    change ((s.reg 2#5).toNat - 432) % 16 = 0
    omega
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,by rw [h.stack];exact low⟩
  · rw [h.stack_eq];exact good.extent _ _ a
  · rw [h.stack_eq];exact fun p x => keep_read run p (read p (good.inside _ _ a p x))
  · rw [h.stack_eq];exact fun p x => keep_write run p (write p (good.inside _ _ a p x))
  · rw [point];exact ⟨good.extent _ _ b,fun p x => keep_read run p (read p (good.inside _ _ b p x))⟩
  · rw [scalar];exact ⟨good.extent _ _ c,fun p x => keep_read run p (read p (good.inside _ _ c p x))⟩
  · rw [h.point,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,
      ← Nat.mod_mod_of_dvd (layoutAt s).low.toNat (by decide : 8 ∣ 16),low]
    decide
  · rw [h.scalar,← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16),low]
  · rw [h.stack_eq,point];exact good.separate _ _ _ _ (by decide) b
  · rw [h.stack_eq,scalar];exact good.separate _ _ _ _ (by decide) c

end Crypto.BlsSkToPk.RISCV64
