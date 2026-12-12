import Proofs.BlsKeyValidate.RISCVImage
import Proofs.BlsKeyValidatePoint.RISCVAmbient

set_option maxRecDepth 22000
set_option maxHeartbeats 4800000

namespace Crypto.BlsKeyValidate.RISCV64

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent reg_put reg_advance reg_zero pc_put pc_advance)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree ScalarBoard ScheduledCode RAMWindow)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded public_fragment)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow reservedStack savedOffset callerEnter savedBase caller_enter_execution scalar)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot ScopedPermissions within_scope)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun Replay Loaded checkFragment fragment_replay)
open Crypto.BlsKeyValidate.Image (riscvInstructions)
open Crypto.BlsFp2Sgn0.RISCV64 (execute execute_append lift_execute)
open Crypto.BlsFp6Mul.RISCV64 (move view view_mem restricted_read8 restricted_exec restricted_scope)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun)
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.Keccak256 (CodeLoaded byteLength)

def launch : List Op := capture ++ [pointCall]

theorem launch_checked : checkFragment riscvInstructions 0 launch = true := by decide +kernel

structure Captured (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5 - 256#64
  output : t.reg 18#5 = s.reg 11#5
  parserInput : t.reg 10#5 = s.reg 10#5
  scratch : t.reg 11#5 = t.reg 2#5
  pc : t.pc = s.pc + 32#64
  memory : t.mem = writeWords s.mem (savedBase s)
    (fun i => s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
theorem capture_effect (s : CPU) : Captured s (execute capture s) := by
  obtain ⟨regs, pc, mem⟩ := caller_enter_execution s 144
  let t := Crypto.Poly1305.RISCV64.execute (callerEnter 144) s
  have prepare : execute capture s = execute [move 18 11, move 11 2] t := by
    rw [capture, execute_append, lift_execute]
  have stack : t.reg 2#5 = s.reg 2#5 - 256#64 := by
    change (if 2#5 = 0#5 then 0#64 else t.regs[2]) = _
    rw [regs]
    simp [CPU.put, reservedStack]
  have input : t.reg 10#5 = s.reg 10#5 := by
    change (if 10#5 = 0#5 then 0#64 else t.regs[10]) = _
    rw [regs]
    simp [CPU.put, CPU.reg]
  have output : t.reg 11#5 = s.reg 11#5 := by
    change (if 11#5 = 0#5 then 0#64 else t.regs[11]) = _
    rw [regs]
    simp [CPU.put, CPU.reg]
  change t.pc = _ at pc
  change t.mem = _ at mem
  rw [prepare]
  constructor <;> simp (config := {decide := true}) [execute, move,
    Op.step, scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, pc_put, pc_advance, reg_advance, stack, input, output, pc, mem, BitVec.add_assoc]
  exact reg_zero t

structure Entered (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = pointBase base
  link : t.reg 1#5 = base + 36#64
  stack : t.reg 2#5 = s.reg 2#5 - 256#64
  input : t.reg 10#5 = s.reg 10#5
  scratch : t.reg 11#5 = s.reg 2#5 - 256#64
  output : t.reg 18#5 = s.reg 11#5
  memory : t.mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

theorem launch_effect {base : Addr} {s : CPU} (pc : s.pc = base) :
    Entered base s (runDecoded launch s) := by
  let prepared := runDecoded capture s
  have cap : Captured s prepared := capture_effect s
  have atCall : prepared.pc = base + BitVec.ofNat 64 32 := by rw [cap.pc, pc]
  have call := BlsG1InSubgroup.RISCV64.call_effect prepared base (-176) 32 atCall
  have kept : (runDecoded [pointCall] prepared).reg 18#5 = prepared.reg 18#5 := by
    apply Crypto.AES128CTR.RISCV64.run_keeps_register
    decide +kernel
  rw [launch, Crypto.AES128CTR.RISCV64.run_append]
  change Entered base s (runDecoded [pointCall] prepared)
  exact ⟨call.1, call.2.1, call.2.2.1.trans cap.stack, call.2.2.2.1.trans cap.parserInput,
    call.2.2.2.2.1.trans (cap.scratch.trans cap.stack), kept.trans cap.output,
    call.2.2.2.2.2.2.trans cap.memory⟩

theorem launch_data (s : CPU) (grant : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 144 + savedOffset 144 slot) .double).permitted s.mem = true) :
    DataGrants launch s := by
  rw [launch, Crypto.AES128CTR.RISCV64.data_grants_append]
  refine ⟨?_, DataGrants.no_memory _ _ (by decide +kernel)⟩
  rw [capture, Crypto.AES128CTR.RISCV64.data_grants_append]
  exact ⟨Crypto.AES128CTR.RISCV64.caller_enter_data s 144 grant, DataGrants.no_memory _ _ (by decide +kernel)⟩

theorem launch_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations launch s = observations launch t := by
  have same : PublicFlow [2#5] s t :=
    ⟨pc, fun r member => by have eq : r = 2#5 := List.mem_singleton.mp member; subst r; exact sp⟩
  exact (public_fragment (ops := launch) (selected := []) (by decide +kernel) same).1

theorem retire_owned_replay {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s expected : CPU} {events : List (List Access)} {machine : Machine}
    (replay : Replay riscvInstructions base s events expected)
    (access : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    (placed : ScheduledCode env riscvInstructions base s)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ final out, NativeRun env tick machine s events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧ BorrowAgreement scope.protected expected out := by
  obtain ⟨out,scheduled,same⟩ := replay.scheduled env tick (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (access e he a ha)) placed.held
  obtain ⟨final,run,observed,stable⟩ := scheduled.to_sail wrapper_sail_image placed ram access board state
  exact ⟨final,out,NativeRun.of_segment (incl := fun _ h => h) .aes run,observed,stable,same⟩

theorem retire_ambient_fragment {base : Addr} {scope : BorrowScope}
    {env : MemorySchedule scope.protected} {tick off : Nat}
    {s : CPU} {machine : Machine} {ops : List Op}
    (checked : checkFragment riscvInstructions off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (align : base.toNat % 2 = 0)
    (placed : ScheduledCode env riscvInstructions base s)
    (grants : DataGrants ops s) (localGrants : DataGrants ops (view scope s))
    (trace : observations ops (view scope s) = observations ops s)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ final out, NativeRun env tick machine s (observations ops s) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected (runDecoded ops s) out ∧
      ∀ e ∈ observations ops s, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  let localCPU := view scope s
  have localImage : CodeLoaded (fun p => UInt8.ofBitVec (localCPU.mem.read8 p)) base riscvInstructions := by
    intro j hj
    change UInt8.ofBitVec ((view scope s).mem.read8 _) = _
    rw [view_mem,restricted_read8]
    exact placed.image j hj
  have exec : s.mem.canExec base (byteLength riscvInstructions) = true := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j hj
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp placed.place.executable j (by omega)
  have localCode : Crypto.Poly1305.RISCV64.CodeGrants riscvInstructions base localCPU :=
    ⟨align, by rw [show localCPU.mem = _ from view_mem _ _, restricted_exec placed.held]; exact exec⟩
  have localReplay := fragment_replay checked (show localCPU.pc = _ from pc) localImage localCode localGrants
  have access := localReplay.borrowed_accesses (restricted_scope scope s.mem)
  rw [trace] at access
  have replay := fragment_replay checked pc placed.image ⟨align,exec⟩ grants
  obtain ⟨final,out,run,observed,stable,same⟩ := retire_owned_replay replay access placed ram board state
  exact ⟨final,out,run,observed,stable,same,access⟩

end Crypto.BlsKeyValidate.RISCV64
