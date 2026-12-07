import Proofs.BlsFp2Sqrt.RISCVImaginary

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access reg_advance reg_zero memory_advance pc_advance)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_append observations_append data_grants_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_grants sizedPhaseChecked SizedWindows)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.BlsFp2Sqrt (mask)

def rootPacket : List Op := chooseRoot ++ [rootBranch]
def rootHead := chooseRoot.take 9
def rootTail := chooseRoot.drop 9 ++ [rootBranch]
def rootIteration (s : CPU) := rootBranch.step (runDecoded chooseRoot s)

def rootWrite (s : CPU) (swap : Bool) :=
  (s.mem.write64 (s.reg 12)
    (if swap then s.mem.read64 (s.reg 11+48#64) else s.mem.read64 (s.reg 11))).write64
    (s.reg 12+48#64) (if swap then s.mem.read64 (s.reg 11) else s.mem.read64 (s.reg 11+48#64))

structure RootIteration (s out : CPU) (swap : Bool) (n : Nat) : Prop where
  memory : out.mem = rootWrite s swap
  src : out.reg 11 = s.reg 11+8#64
  dst : out.reg 12 = s.reg 12+8#64
  mask : out.reg 8 = s.reg 8
  count : out.reg 13 = BitVec.ofNat 64 n
  pc : out.pc = if n = 0 then s.pc+26#64 else s.pc

private theorem branch_root (s : CPU) :
    rootBranch.step s = if s.reg 13 = 0 then s.advance 2 else { s with pc := s.pc - 24#64 } := by
  change (if s.reg 13 != s.reg 0 then {s with pc := s.pc+(-24#64)} else s.advance 2) = _
  rw [reg_zero]
  by_cases h : s.reg 13 = 0 <;> simp [h, BitVec.sub_eq_add_neg]

attribute [local irreducible] runDecoded in
set_option maxRecDepth 18000 in
theorem root_iteration (s : CPU) (swap : Bool) (oldMask : s.reg 8 = mask swap) {n : Nat}
    (fits : n < 6) (count : s.reg 13 = BitVec.ofNat 64 (n+1)) :
    RootIteration s (rootIteration s) swap n := by
  let mid := runDecoded chooseRoot s
  have effect := root_selected s swap oldMask
  have countDown : mid.reg 13 = BitVec.ofNat 64 n := by
    rw [show mid.reg 13 = _ from effect.counter, count, BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact BitVec.add_zero _
  change RootIteration s (rootBranch.step mid) swap n
  rw [branch_root]
  by_cases final : n = 0
  · subst n
    rw [if_pos (show mid.reg 13 = 0 from countDown)]
    have pc : (mid.advance 2).pc = s.pc+26#64 := by
      rw [pc_advance, show mid.pc = _ from effect.pc, BitVec.add_assoc]; rfl
    exact ⟨(memory_advance _ _).trans effect.memory, (reg_advance _ _ _).trans effect.work,
      (reg_advance _ _ _).trans effect.output, (reg_advance _ _ _).trans effect.mask,
      (reg_advance _ _ _).trans countDown, pc⟩
  · have nz : mid.reg 13 ≠ 0 := by
      intro h
      have equal := congrArg BitVec.toNat (countDown.symm.trans h)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)] at equal
      exact final equal
    rw [if_neg nz]
    let next : CPU := {mid with pc := mid.pc-24#64}
    have mx : next.mem = mid.mem := rfl
    have rx (r : Reg) : next.reg r = mid.reg r := rfl
    have pc : mid.pc-24#64 = s.pc := by rw [show mid.pc = _ from effect.pc, BitVec.add_sub_cancel]
    exact ⟨mx.trans effect.memory, (rx 11).trans effect.work, (rx 12).trans effect.output,
      (rx 8).trans effect.mask, (rx 13).trans countDown, pc.trans (if_neg final).symm⟩

abbrev RootGrant (s : CPU) := SizedWindows 56 [11] [12] s

private theorem root_grants {s : CPU} (perms : RootGrant s) : DataGrants rootPacket s := by
  have all : rootPacket = rootHead ++ rootTail := by decide +kernel
  rw [all, data_grants_append]
  exact ⟨sized_phase_grants perms (by decide +kernel), ⟨rfl,rfl,rfl,rfl,trivial⟩⟩

def rootEvents (pc src dst : Addr) : List (List Access) :=
  [[.fetch pc 2, .read src .double], [.fetch (pc+2#64) 2, .read (src+48#64) .double],
    [.fetch (pc+4#64) 2], [.fetch (pc+6#64) 2], [.fetch (pc+8#64) 2], [.fetch (pc+10#64) 2],
    [.fetch (pc+12#64) 2], [.fetch (pc+14#64) 2, .write dst .double],
    [.fetch (pc+16#64) 2, .write (dst+48#64) .double], [.fetch (pc+18#64) 2],
    [.fetch (pc+20#64) 2], [.fetch (pc+22#64) 2], [.fetch (pc+24#64) 2]]

private theorem move_observes (s : CPU) (d r : Reg) : (move d r).accesses s = [.fetch s.pc 2] := rfl

set_option maxRecDepth 18000 in
private theorem root_observes (s : CPU) : observations rootPacket s = rootEvents s.pc (s.reg 11) (s.reg 12) := by
  have all : rootPacket = rootHead ++ rootTail := by decide +kernel
  rw [all, observations_append]
  have pc : (runDecoded rootHead s).pc = s.pc+18#64 :=
    linear_run_pc rootHead s (by decide +kernel)
  have tail : observations rootTail (runDecoded rootHead s) = (rootEvents s.pc (s.reg 11) (s.reg 12)).drop 9 := by
    let mid := runDecoded rootHead s
    change [[Access.fetch mid.pc 2], [.fetch (mid.pc+2#64) 2], [.fetch (mid.pc+2#64+2#64) 2],
      [.fetch (mid.pc+2#64+2#64+2#64) 2]] = _
    rw [show mid.pc = _ from pc]
    simp only [BitVec.add_assoc]
    rfl
  rw [tail]
  have head : observations rootHead s = (rootEvents s.pc (s.reg 11) (s.reg 12)).take 9 := by
    simp (config := {decide := true}) only [rootHead, chooseRoot, List.take_succ_cons, List.take_zero, observations,
      selection_load_accesses, selection_store_accesses, selection_xor_accesses, selection_and_accesses, move_observes,
      load_step, xor_step, and_step, select_move_step, store_step, reg_advance, Crypto.RISCV64.reg_put,
      Crypto.RISCV64.reg_write, Crypto.RISCV64.pc_put, pc_advance, Crypto.RISCV64.pc_write, if_pos, if_neg,
      BitVec.add_zero, BitVec.add_assoc]
    rfl
  rw [head, List.take_append_drop]

private theorem execution_view (code : List Op) (s : CPU) :
    Crypto.P256.ModAdd.RISCV64.execute code s = runDecoded code s := rfl

private theorem execution_one (op : Op) (s : CPU) : runDecoded [op] s = op.step s := rfl

attribute [local irreducible] runDecoded in
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 18000 in
theorem root_replay {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (perms : RootGrant s) (pc : s.pc = base+298#64) :
    Replay riscvInstructions base s (rootEvents s.pc (s.reg 11) (s.reg 12)) (rootIteration s) := by
  have cert : Crypto.P256.ModAdd.RISCV64.Linked.checkFragment riscvInstructions 298 rootPacket = true :=
    selection_image.2
  have step : Replay riscvInstructions base s (observations rootPacket s) (runDecoded rootPacket s) :=
    (execution_view rootPacket s) ▸
      fragment_replay cert (show s.pc = base+BitVec.ofNat 64 298 from pc) (ctx.mapped.encoded .wrapper)
        (ctx.mapped.grants c .wrapper) (root_grants perms)
  have execution : runDecoded rootPacket s = rootIteration s := by
    unfold rootPacket
    rw [run_append]
    exact execution_one _ _
  exact execution ▸ (root_observes s ▸ step)

end Crypto.BlsFp2Sqrt.RISCV64
