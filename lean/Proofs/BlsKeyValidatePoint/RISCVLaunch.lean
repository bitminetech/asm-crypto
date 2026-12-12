import Proofs.BlsKeyValidatePoint.RISCVCopyReplay
import Proofs.AES128CTR.RISCV64CallerData
import Proofs.BlsG1Uncompress.RISCVImageEqual

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Crypto.BlsKeyValidatePoint.RISCV64

open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree ScalarBoard ScheduledCode RAMWindow)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded public_fragment)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow reservedStack savedOffset callerEnter savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded checkFragment)
open Crypto.BlsKeyValidatePoint.Image (riscvInstructions)
open Crypto.BlsFp12Conjugate (slice)

def parserBase (base : Addr) : Addr := base + BitVec.ofInt 64 (-10896)
def subgroupBase (base : Addr) : Addr := base + BitVec.ofInt 64 (-11392)
def parserLaunch : List Op := capture ++ [parserCall]
def subgroupLaunch : List Op := subgroupArgs ++ [subgroupCall]
def pointSlot (s : CPU) : Region := slice (fullStack s) 2496 144
def flagSlot (s : CPU) : Region := slice (fullStack s) 2640 8
def savedSlot (s : CPU) : Region := slice (fullStack s) 2656 104

theorem launch_fragments :
    checkFragment riscvInstructions 0 parserLaunch = true ∧
    checkFragment riscvInstructions 68 subgroupLaunch = true := by decide +kernel

structure ParserEntered (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = parserBase base
  link : t.reg 1#5 = base + 38#64
  stack : t.reg 2#5 = s.reg 2#5 - 272#64
  input : t.reg 10#5 = s.reg 10#5
  scratch : t.reg 11#5 = (pointSlot s).base
  output : t.reg 18#5 = s.reg 11#5
  memory : t.mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

theorem launch_parser_effect {base : Addr} {s : CPU} (pc : s.pc = base) :
    ParserEntered base s (runDecoded parserLaunch s) := by
  let prepared := runDecoded capture s
  have cap : Captured s prepared := capture_effect s
  have atCall : prepared.pc = base + BitVec.ofNat 64 34 := by rw [cap.pc, pc]
  have call := BlsG1InSubgroup.RISCV64.call_effect prepared base (-10896) 34 atCall
  have kept : (runDecoded [parserCall] prepared).reg 18#5 = prepared.reg 18#5 := by
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    decide +kernel
  rw [parserLaunch, Crypto.AES128CTR.RISCV64.run_append]
  change ParserEntered base s (runDecoded [parserCall] prepared)
  refine ⟨call.1, call.2.1, call.2.2.1.trans cap.stack, call.2.2.2.1.trans cap.parserInput,
    ?_, kept.trans cap.output, call.2.2.2.2.2.2.trans cap.memory⟩
  have address : (pointSlot s).base = s.reg 2#5 - 272#64 := by
    unfold pointSlot slice fullStack
    dsimp only
    bv_omega
  exact call.2.2.2.2.1.trans (cap.scratch.trans (cap.stack.trans address.symm))

theorem parser_launch_grants (s : CPU)
    (grant : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 160 + savedOffset 160 slot) .double).permitted s.mem = true) :
    DataGrants parserLaunch s := by
  rw [parserLaunch, Crypto.AES128CTR.RISCV64.data_grants_append]
  refine ⟨?_, DataGrants.no_memory _ _ (by decide +kernel)⟩
  rw [capture, Crypto.AES128CTR.RISCV64.data_grants_append]
  exact ⟨Crypto.AES128CTR.RISCV64.caller_enter_data s 160 grant, DataGrants.no_memory _ _ (by decide +kernel)⟩

theorem parser_launch_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations parserLaunch s = observations parserLaunch t := by
  have same : PublicFlow [2#5] s t :=
    ⟨pc, fun r member => by have eq : r = 2#5 := List.mem_singleton.mp member; subst r; exact sp⟩
  exact (public_fragment (ops := parserLaunch) (selected := []) (by decide +kernel) same).1

theorem launch_parser_sail {base : Addr} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick : Nat} {s : CPU} {m : Machine}
    (pc : s.pc = base) (image : Loaded riscvInstructions base s.mem) (code : CodeGrants riscvInstructions base s)
    (grant : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 160 + savedOffset 160 slot) .double).permitted s.mem = true)
    (perms : ScopedPermissions scope s.mem)
    (placed : ScheduledCode env riscvInstructions base s)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ final out, NativeRun env tick m s (observations parserLaunch s) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree m final ∧
      BorrowAgreement scope.protected (runDecoded parserLaunch s) out ∧
      ∀ e ∈ observations parserLaunch s, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  obtain ⟨final, out, path, view, stable, agree, access⟩ :=
    retire_fragment launch_fragments.1 (by simpa using pc) image code (parser_launch_grants s grant)
      (⟨rfl,rfl,fun _ _ => rfl⟩) perms placed ram board state
  exact ⟨final, out, NativeRun.of_segment (incl := fun _ h => h) .aes path, view, stable, agree, access⟩

#print axioms launch_parser_sail

end Crypto.BlsKeyValidatePoint.RISCV64
