import Proofs.Ed25519Hash.RISCV64Native

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace NativeOp nativeInstruction)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restrictMem restricted_read8)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Reference.Ed25519HashRFC (reference)

structure ScheduledResult {base : Addr} (c : NativeCall base) (before after : Machine) (out : CPU) : Prop where
  abi : ReturnedABI c.cpu out
  state : StateAgrees after out
  machine : SystemRegistersAgree before after
  digest : ∀ i : Fin 64, out.mem.read8 (c.cpu.reg 13#5 + BitVec.ofNat 64 i.val) =
    (reference c.prefixBytes c.message.bytes).2[i.val].toBitVec
  shared : ∀ p, c.scope.shared p → out.mem.cells p = c.cpu.mem.cells p

set_option maxRecDepth 8192 in
private theorem transfer {base : Addr} (c : NativeCall base) {serial : CPU} {events}
    (run : Finished c.closeCall serial events)
    (env : MemorySchedule c.scope.protected) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (state : StateAgrees m c.cpu) :
    ∃ next out, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env
      tick m c.cpu events next out ∧ ScheduledResult c m next out := by
  have path : BorrowedSailTrace c.scope.protected (view c.scope c.cpu) events serial := run.path
  obtain ⟨next, out, replay, updated, agree, systems, fixed⟩ :=
    path.scheduleAmbient env tick c.cpu (BorrowAgreement.refl _ _) m board state
  have reg (r : Crypto.RISCV64.Reg) : out.reg r = serial.reg r := by
    have properties : serial.regs = out.regs := agree.registers
    unfold CPU.reg
    rw [properties]
  refine ⟨next, out, replay, ⟨⟨agree.pc.symm.trans run.abi.pc,
    (reg _).trans run.abi.stack, (reg _).trans run.abi.status,
    fun i => (reg _).trans (run.abi.saved i)⟩, updated, systems, ?_, ?_⟩⟩
  · intro i
    let p := c.cpu.reg 13#5 + BitVec.ofNat 64 i.val
    have owned : c.scope.protected p := .inr (.inr
      (caller_region_contains_offset (digestRegion c.cpu) c.outputRAM.noWrap i.val i.isLt))
    have values : (restrictMem c.scope out.mem).read8 p = serial.mem.read8 p :=
      read8_of_cell p (agree.memory p owned).symm
    exact ((restricted_read8 c.scope out.mem p).symm.trans values).trans (run.bytes i)
  · exact fun p h => fixed p h (c.separated p h)

theorem hash_scheduled {base : Addr} (c : NativeCall base)
    (env : MemorySchedule c.scope.protected) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (state : StateAgrees m c.cpu) :
    ∃ events next out, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env
      tick m c.cpu events next out ∧ ScheduledResult c m next out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess c.scope (memoryEvent a) := by
  obtain ⟨_, events, serial⟩ := finished c.closeCall c.rights
  obtain ⟨next, out, replay, result⟩ := transfer c serial env tick m board state
  exact ⟨events, next, out, replay, result, serial.path.accesses c.rights⟩

theorem hash_scheduled_matched {base : Addr} (s t : NativeCall base)
    (agreement : PublicCall s.closeCall.toStreamingCall t.closeCall.toStreamingCall)
    (envS : MemorySchedule s.scope.protected) (envT : MemorySchedule t.scope.protected)
    (tickS tickT : Nat) (m n : Machine) (sm : ScalarBoard m) (tn : ScalarBoard n)
    (stateS : StateAgrees m s.cpu) (stateT : StateAgrees n t.cpu) :
    ∃ events nextS nextT outS outT,
      OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses envS tickS m s.cpu events nextS outS ∧
      OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses envT tickT n t.cpu events nextT outT ∧
      ScheduledResult s m nextS outS ∧ ScheduledResult t n nextT outT ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess s.scope (memoryEvent a)) ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess t.scope (memoryEvent a)) := by
  obtain ⟨events, _, _, left, right⟩ := finished_matched agreement s.rights t.rights
  obtain ⟨nextS, outS, traceS, resultS⟩ := transfer s left envS tickS m sm stateS
  obtain ⟨nextT, outT, traceT, resultT⟩ := transfer t right envT tickT n tn stateT
  exact ⟨events, nextS, nextT, outS, outT, traceS, traceT, resultS, resultT,
    left.path.accesses s.rights, right.path.accesses t.rights⟩

end Crypto.Ed25519.Hash.RISCV64
