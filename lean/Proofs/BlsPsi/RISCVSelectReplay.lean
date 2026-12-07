import Proofs.BlsPsi.RISCVSelect
import Proofs.BlsFp2Sqrt.RISCVRootLoop

namespace Crypto.BlsPsi.RISCV64

open Crypto.BlsPsi2 (finiteMask)
open Crypto.RISCV64 (Addr CPU Reg Access reg_advance reg_zero memory_advance pc_advance)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_append observations_append)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_grants SizedWindows)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay checkFragment Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFp2Sqrt.RISCV64 (selection_load_accesses selection_store_accesses selection_xor_accesses
  selection_and_accesses load_step store_step xor_step and_step)

def selectSite : Nat := 238
def iteration (s : CPU) : CPU := loopBack.step (runDecoded selectPrefix s)

structure Selection (s t : CPU) (finite : Bool) (left : Nat) : Prop where
  memory : t.mem = s.mem.write64 (s.reg 15) (s.mem.read64 (if finite then s.reg 14 else s.reg 13))
  dst : t.reg 15 = s.reg 15+8#64
  old : t.reg 13 = s.reg 13+8#64
  src : t.reg 14 = s.reg 14+8#64
  count : t.reg 12 = BitVec.ofNat 64 left
  mask : t.reg 16 = s.reg 16
  point : t.reg 9 = s.reg 9
  stack : t.reg 2 = s.reg 2
  pc : t.pc = if left = 0 then s.pc+24#64 else s.pc

private theorem select_branch (s mid : CPU) (finite : Bool) (p : WordSelected s mid finite)
    {left : Nat} (fits : left < 36) (count : mid.reg 12 = BitVec.ofNat 64 left) :
    Selection s (loopBack.step mid) finite left := by
  rw [branch_step]
  by_cases last : left = 0
  · subst left
    rw [if_pos (show mid.reg 12 = 0 from count)]
    exact ⟨(memory_advance _ _).trans p.memory,(reg_advance _ _ _).trans p.dst,
      (reg_advance _ _ _).trans p.old,(reg_advance _ _ _).trans p.src,(reg_advance _ _ _).trans count,
      (reg_advance _ _ _).trans p.mask,(reg_advance _ _ _).trans p.point,
      (reg_advance _ _ _).trans p.stack,by rw [pc_advance,p.pc,BitVec.add_assoc]; rfl⟩
  · have nonzero : mid.reg 12 ≠ 0 := by
      intro zero
      have same := congrArg BitVec.toNat (count.symm.trans zero)
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : left < 2^64)] at same
      exact last same
    rw [if_neg nonzero]
    exact ⟨p.memory,p.dst,p.old,p.src,count,p.mask,p.point,p.stack,
      by rw [if_neg last]; change mid.pc-22#64 = _; rw [p.pc,BitVec.add_sub_cancel]⟩

attribute [local irreducible] runDecoded in
theorem iteration_effect (s : CPU) (finite : Bool) (mask : s.reg 16 = finiteMask finite)
    {left : Nat} (fits : left < 36) (count : s.reg 12 = BitVec.ofNat 64 (left+1)) :
    Selection s (iteration s) finite left := by
  let mid := runDecoded selectPrefix s
  have p : WordSelected s mid finite := select_prefix s finite mask
  have down : mid.reg 12 = BitVec.ofNat 64 left := by
    rw [p.count,count,BitVec.ofNat_add,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact BitVec.add_zero _
  exact select_branch s mid finite p fits down

def events (pc old src dst : Addr) : List (List Access) :=
  [[.fetch pc 2,.read old .double],[.fetch (pc+2#64) 2,.read src .double],
   [.fetch (pc+4#64) 2],[.fetch (pc+6#64) 4],[.fetch (pc+10#64) 2],
   [.fetch (pc+12#64) 2,.write dst .double],[.fetch (pc+14#64) 2],
   [.fetch (pc+16#64) 2],[.fetch (pc+18#64) 2],[.fetch (pc+20#64) 2],[.fetch (pc+22#64) 2]]

private theorem and_mask_accesses (s : CPU) : andMask.accesses s = [.fetch s.pc 4] := rfl

def wordBody : List Op := selectPrefix.take 6
def wordTail : List Op := selectPrefix.drop 6 ++ [loopBack]

abbrev SelectionGrants (s : CPU) := SizedWindows 8 [13,14] [15] s

theorem selection_grants {s : CPU} (perms : SelectionGrants s) : DataGrants selection s := by
  rw [show selection = wordBody ++ wordTail by decide +kernel,Crypto.AES128CTR.RISCV64.data_grants_append]
  exact ⟨sized_phase_grants perms (by decide +kernel),⟨rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

set_option maxRecDepth 18000 in
theorem selection_events (s : CPU) :
    observations selection s = events s.pc (s.reg 13) (s.reg 14) (s.reg 15) := by
  rw [show selection = wordBody ++ wordTail by decide +kernel,observations_append]
  have pc : (runDecoded wordBody s).pc = s.pc+14#64 :=
    Crypto.AES128CTR.RISCV64.linear_run_pc wordBody s (by decide +kernel)
  let mid := runDecoded wordBody s
  have tail : observations wordTail mid = (events s.pc (s.reg 13) (s.reg 14) (s.reg 15)).drop 6 := by
    change [[Access.fetch mid.pc 2],[.fetch (mid.pc+2#64) 2],[.fetch (mid.pc+2#64+2#64) 2],
      [.fetch (mid.pc+2#64+2#64+2#64) 2],[.fetch (mid.pc+2#64+2#64+2#64+2#64) 2]] = _
    rw [show mid.pc = _ from pc]
    simp only [BitVec.add_assoc]
    rfl
  rw [tail]
  have head : observations wordBody s = (events s.pc (s.reg 13) (s.reg 14) (s.reg 15)).take 6 := by
    simp (config := {decide := true}) only [wordBody,selectPrefix,List.take_succ_cons,List.take_zero,observations,
      selection_load_accesses,selection_store_accesses,selection_xor_accesses,and_mask_accesses,
      load_step,xor_step,and_mask_step,store_step,reg_advance,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_write,
      Crypto.RISCV64.pc_put,pc_advance,Crypto.RISCV64.pc_write,if_pos,if_neg,BitVec.add_zero,BitVec.add_assoc]
    simp only [show (0 : Addr) = 0#64 from rfl,BitVec.add_zero]
    rfl
  rw [head,List.take_append_drop]

private theorem selection_run (s : CPU) :
    Crypto.P256.ModAdd.RISCV64.execute selection s = iteration s := by
  change runDecoded selection s = iteration s
  rw [selection,run_append,iteration]
  rfl

set_option maxRecDepth 18000 in
theorem selection_replay {base : Addr} {s : CPU}
    (pc : s.pc = base+BitVec.ofNat 64 selectSite)
    (loaded : Loaded riscvInstructions base s.mem) (text : CodeGrants riscvInstructions base s)
    (perms : SelectionGrants s) :
    Replay riscvInstructions base s (events s.pc (s.reg 13) (s.reg 14) (s.reg 15)) (iteration s) := by
  have path := fragment_replay selection_image pc loaded text (selection_grants perms)
  rw [selection_events,selection_run] at path
  exact path

end Crypto.BlsPsi.RISCV64
