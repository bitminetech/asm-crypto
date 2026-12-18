import Proofs.BlsG2Decode.RISCVRetirement
import Proofs.BlsG2Decode.RISCVRouting
import Proofs.AES128CTR.RISCV64PublicFragment
import Proofs.AES128CTR.RISCV64CallerData


set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree ScalarBoard ScheduledCode RAMWindow)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded public_fragment)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow reservedStack savedOffset callerEnter savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded checkFragment)
open Crypto.BlsG2Decode.Image (riscvInstructions)
open Crypto.BlsFp12Conjugate (slice)

def parserLaunch : List Op := capture ++ [parserCall]
def savedSlot (s : CPU) : Region := slice (fullStack s) 3792 104

theorem launch_fragments :
    checkFragment riscvInstructions 0 parserLaunch = true ∧
    checkFragment riscvInstructions 40 subgroupLaunch = true := by decide +kernel

structure ParserEntered (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = parserBase base
  link : t.reg 1#5 = base + 38#64
  stack : t.reg 2#5 = s.reg 2#5 - 416#64
  input : t.reg 10#5 = s.reg 10#5
  scratch : t.reg 11#5 = (pointSlot s).base
  output : t.reg 18#5 = s.reg 11#5
  memory : t.mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

theorem launch_parser_effect {base : Addr} {s : CPU} (pc : s.pc = base) :
    ParserEntered base s (runDecoded parserLaunch s) := by
  let prepared := runDecoded capture s
  have cap : Captured s prepared := capture_effect s
  have atCall : prepared.pc = base + BitVec.ofNat 64 34 := by rw [cap.pc, pc]
  have call := BlsG1InSubgroup.RISCV64.call_effect prepared base (-560) 34 atCall
  have kept : (runDecoded [parserCall] prepared).reg 18#5 = prepared.reg 18#5 := by
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    decide +kernel
  rw [parserLaunch, Crypto.AES128CTR.RISCV64.run_append]
  change ParserEntered base s (runDecoded [parserCall] prepared)
  refine ⟨call.1, call.2.1, call.2.2.1.trans cap.stack, call.2.2.2.1.trans cap.parserInput,
    ?_, kept.trans cap.output, call.2.2.2.2.2.2.trans cap.memory⟩
  have address : (pointSlot s).base = s.reg 2#5 - 416#64 := by
    unfold pointSlot slice fullStack
    dsimp only
    bv_omega
  exact call.2.2.2.2.1.trans (cap.scratch.trans (cap.stack.trans address.symm))

theorem parser_launch_grants (s : CPU)
    (grant : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 304 + savedOffset 304 slot) .double).permitted s.mem = true) :
    DataGrants parserLaunch s := by
  rw [parserLaunch, Crypto.AES128CTR.RISCV64.data_grants_append]
  refine ⟨?_, DataGrants.no_memory _ _ (by decide +kernel)⟩
  rw [capture, Crypto.AES128CTR.RISCV64.data_grants_append]
  exact ⟨Crypto.AES128CTR.RISCV64.caller_enter_data s 304 grant, DataGrants.no_memory _ _ (by decide +kernel)⟩

theorem parser_launch_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations parserLaunch s = observations parserLaunch t := by
  have same : PublicFlow [2#5] s t :=
    ⟨pc, fun r member => by have eq : r = 2#5 := List.mem_singleton.mp member; subst r; exact sp⟩
  exact (public_fragment (ops := parserLaunch) (selected := []) (by decide +kernel) same).1

theorem routes_public {s t : CPU} (pc : s.pc = t.pc) :
    observations [parserGuard] s = observations [parserGuard] t := by
  change [[Access.fetch s.pc 2]] = [[Access.fetch t.pc 2]]
  rw [pc]

theorem subgroup_launch_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations subgroupLaunch s = observations subgroupLaunch t :=
  (public_fragment (ops := subgroupLaunch) (known := [2#5, 0#5]) (selected := []) (by decide +kernel)
    ⟨pc, fun r member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact sp
      · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm⟩).1

theorem subgroup_routes_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations [subgroupFlag, subgroupGuard] s = observations [subgroupFlag, subgroupGuard] t := by
  change [[Access.fetch s.pc 2, Access.read (s.reg 2#5 + 288#64) .double], [Access.fetch (s.pc + 2#64) 4]] =
    [[Access.fetch t.pc 2, Access.read (t.reg 2#5 + 288#64) .double], [Access.fetch (t.pc + 2#64) 4]]
  rw [pc, sp]

#print axioms launch_fragments
#print axioms launch_parser_effect
#print axioms parser_launch_grants
#print axioms parser_launch_public
#print axioms routes_public
#print axioms subgroup_launch_public
#print axioms subgroup_routes_public

end Crypto.BlsG2Decode.RISCV64
