import Proofs.BlsPsi2.RISCVNormalizeLoop

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access reg_advance reg_zero reg_put reg_write pc_put pc_advance pc_write)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_append observations_append data_grants_append)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_grants SizedWindows sizedPhaseChecked)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay checkFragment Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsPsi2.RISCVScalar (selection_load_accesses selection_store_accesses selection_and_accesses
  load_step store_step and_step)

def normalEvents (pc dst src : Addr) : List (List Access) :=
  [[.fetch pc 2,.read src .double],[.fetch (pc+2#64) 2],
   [.fetch (pc+4#64) 2,.write dst .double],[.fetch (pc+6#64) 2],
   [.fetch (pc+8#64) 2],[.fetch (pc+10#64) 2],[.fetch (pc+12#64) 2]]

def zeroEvents (pc dst : Addr) : List (List Access) :=
  [[.fetch pc 2,.write dst .double],[.fetch (pc+2#64) 2],[.fetch (pc+4#64) 2],[.fetch (pc+6#64) 2]]

def normalBody := normalPrefix.take 3
def normalTail := normalPrefix.drop 3 ++ [normalizeBranch]
def zeroBody := zeroPrefix.take 1
def zeroTail := zeroPrefix.drop 1 ++ [zeroBranch]

private theorem normal_partition : normalPrefix ++ [normalizeBranch] = normalBody ++ normalTail := by decide +kernel
private theorem zero_partition : zeroPrefix ++ [zeroBranch] = zeroBody ++ zeroTail := by decide +kernel

private theorem normal_events (s : CPU) :
    observations (normalPrefix ++ [normalizeBranch]) s = normalEvents s.pc (s.reg 13) (s.reg 14) := by
  rw [normal_partition,observations_append]
  let mid := runDecoded normalBody s
  have pc : mid.pc = s.pc+6#64 :=
    Crypto.AES128CTR.RISCV64.linear_run_pc normalBody s (by decide +kernel)
  have tail : observations normalTail mid = (normalEvents s.pc (s.reg 13) (s.reg 14)).drop 3 := by
    change [[Access.fetch mid.pc 2],[.fetch (mid.pc+2#64) 2],[.fetch (mid.pc+2#64+2#64) 2],
      [.fetch (mid.pc+2#64+2#64+2#64) 2]] = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have head : observations normalBody s = (normalEvents s.pc (s.reg 13) (s.reg 14)).take 3 := by
    simp (config := {decide := true}) only [normalBody,normalPrefix,List.take_succ_cons,List.take_zero,observations,
      selection_load_accesses,selection_store_accesses,selection_and_accesses,
      load_step,and_step,reg_advance,reg_put,reg_write,pc_put,pc_advance,pc_write,if_pos,if_neg,
      BitVec.add_assoc,show (0 : Addr) = 0#64 from rfl,BitVec.add_zero]
    rfl
  rw [head,tail,List.take_append_drop]

private theorem zero_events (s : CPU) :
    observations (zeroPrefix ++ [zeroBranch]) s = zeroEvents s.pc (s.reg 13) := by
  rw [zero_partition,observations_append]
  let mid := runDecoded zeroBody s
  have pc : mid.pc = s.pc+2#64 := rfl
  have tail : observations zeroTail mid = (zeroEvents s.pc (s.reg 13)).drop 1 := by
    change [[Access.fetch mid.pc 2],[.fetch (mid.pc+2#64) 2],[.fetch (mid.pc+2#64+2#64) 2]] = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have head : observations zeroBody s = (zeroEvents s.pc (s.reg 13)).take 1 := by
    simp only [zeroBody,zeroPrefix,List.take_succ_cons,List.take_zero,observations,selection_store_accesses,
      show (0 : Addr) = 0#64 from rfl,BitVec.add_zero]
    rfl
  rw [head,tail,List.take_append_drop]

theorem normal_replay {base : Addr} {s : CPU} (pc : s.pc = base+178#64)
    (text : Loaded riscvInstructions base s.mem) (grants : CodeGrants riscvInstructions base s)
    (data : SizedWindows 8 [14] [13] s) :
    Replay riscvInstructions base s (normalEvents s.pc (s.reg 13) (s.reg 14)) (normalStep s) := by
  have granted : DataGrants (normalPrefix ++ [normalizeBranch]) s := by
    rw [normal_partition,data_grants_append]
    exact ⟨sized_phase_grants data (by decide +kernel),⟨rfl,rfl,rfl,rfl,trivial⟩⟩
  have path := fragment_replay normal_images.1 pc text grants granted
  rw [normal_events] at path
  have output : Crypto.P256.ModAdd.RISCV64.execute (normalPrefix ++ [normalizeBranch]) s = normalStep s := by
    change runDecoded (normalPrefix ++ [normalizeBranch]) s = _
    rw [run_append]
    rfl
  exact output ▸ path

theorem zero_replay {base : Addr} {s : CPU} (pc : s.pc = base+196#64)
    (text : Loaded riscvInstructions base s.mem) (grants : CodeGrants riscvInstructions base s)
    (data : SizedWindows 8 [] [13] s) :
    Replay riscvInstructions base s (zeroEvents s.pc (s.reg 13)) (zeroStep s) := by
  have granted : DataGrants (zeroPrefix ++ [zeroBranch]) s := by
    rw [zero_partition,data_grants_append]
    exact ⟨sized_phase_grants data (by decide +kernel),⟨rfl,rfl,rfl,trivial⟩⟩
  have path := fragment_replay normal_images.2 pc text grants granted
  rw [zero_events] at path
  have output : Crypto.P256.ModAdd.RISCV64.execute (zeroPrefix ++ [zeroBranch]) s = zeroStep s := by
    change runDecoded (zeroPrefix ++ [zeroBranch]) s = _
    rw [run_append]
    rfl
  exact output ▸ path

end Crypto.BlsPsi2.RISCV64
