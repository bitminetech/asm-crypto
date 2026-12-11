import Proofs.SHA512Update.RISCV64PublicTiming
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.BlsFpSqrt.ARM64.Restricted (view restrictMem)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace NativeOp nativeInstruction)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Update (updateByteList ethLibChain)
open Crypto.SHA512Update.ARM64 (readInput StateMatches)

structure Invocation (base : Addr) where
  serial : CPU
  message : ByteList
  extent : Nat
  caller : CallerMemory base serial message extent
  fit : (readInput serial.mem (serial.reg 10#5)).count.toNat + message.bytes.size < 2^64
  actual : CPU
  projected : BorrowAgreement (updateScope base serial extent).protected
    serial (view (updateScope base serial extent) actual)
  machine : Machine
  board : ScalarBoard machine
  agreement : StateAgrees machine actual

def Invocation.scope {base : Addr} (call : Invocation base) := updateScope base call.serial call.extent

structure Invocation.Env {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule call.scope.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess call.scope (event tick state)

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  abi : CallerABI call.actual out
  value : StateMatches out.mem (call.serial.reg 10#5)
    (updateByteList (readInput call.serial.mem (call.serial.reg 10#5)) call.message call.fit).2
  ethereum : (readInput out.mem (call.serial.reg 10#5)).chain =
    ethLibChain (readInput call.serial.mem (call.serial.reg 10#5)) call.message.bytes.data
  frame : ∀ p, call.scope.shared p → ¬ call.scope.exclusive p → out.mem.cells p = call.actual.mem.cells p

def Scheduled {base : Addr} (call : Invocation base) (env : call.Env) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ next, OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env.schedule 0
    call.machine call.actual events next out ∧ StateAgrees next out ∧ SystemRegistersAgree call.machine next

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Env
  Profile := fun _ => Unit
  scope := Invocation.scope
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound call := 20000 * call.message.bytes.size + 22000
  scheduled := Scheduled
  costed := fun call env _ events out cost => Scheduled call env events out ∧ cost = events.length
  samePublic := fun a b => PublicEntry a.serial b.serial

set_option maxRecDepth 16384 in
private theorem liftResult {base : Addr} (call : Invocation base) (env : call.Env) {out stage : CPU} {events}
    (path : BorrowedSailTrace call.scope.protected call.serial events out)
    (serialABI : ReturnResult call.serial stage out)
    (state : StateMatches out.mem (call.serial.reg 10#5)
      (updateByteList (readInput call.serial.mem (call.serial.reg 10#5)) call.message call.fit).2)
    (eth : (readInput out.mem (call.serial.reg 10#5)).chain =
      ethLibChain (readInput call.serial.mem (call.serial.reg 10#5)) call.message.bytes.data) :
    ∃ final, Scheduled call env events final ∧ Result call final := by
  let ctx := call.serial.reg 10#5
  obtain ⟨next, final, schedule, agree, retained, system, shared⟩ :=
    path.scheduleAmbient env.schedule 0 call.actual call.projected call.machine call.board call.agreement
  have initialReg (r : Crypto.RISCV64.Reg) : call.serial.reg r = call.actual.reg r := by
    unfold CPU.reg
    rw [call.projected.registers]
    rfl
  have finalReg (r : Crypto.RISCV64.Reg) : out.reg r = final.reg r := by
    unfold CPU.reg
    rw [retained.registers]
    rfl
  have abi : CallerABI call.actual final :=
    ⟨retained.pc.symm.trans (serialABI.pc.trans (initialReg _)),
      (finalReg _).symm.trans (serialABI.stack.trans (initialReg _)),
      (finalReg _).symm.trans serialABI.status, fun i =>
      (finalReg _).symm.trans ((serialABI.saved i).trans (initialReg _))⟩
  have observed := readInput_matches call.caller (fun p hit => (retained.memory p (.inr (.inl hit))).symm)
  change StateMatches (restrictMem call.scope final.mem) ctx (readInput out.mem ctx) at observed
  have input := (restricted_input call.scope final.mem ctx).symm
  have chain := (congrArg (·.chain) input).trans observed.chain
  have count := (congrArg (·.count) input).trans observed.count
  have tail := (congrArg (·.tail.toArray) input).trans observed.tail
  exact ⟨final, ⟨next, schedule, agree, system⟩, abi,
    ⟨chain.trans state.chain, count.trans state.count, tail.trans state.tail⟩, chain.trans eth, shared⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency true in
private theorem complete : specification.Complete := by
  intro base call env
  let s := call.serial
  let c := call.caller
  have pub : PublicEntry s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have run {out stage events} (path : BorrowedSailTrace call.scope.protected s events out)
      (bound : events.length ≤ 20000 * call.message.bytes.size + 22000)
      (abi : ReturnResult s stage out)
      (state : StateMatches out.mem (s.reg 10#5)
        (updateByteList (readInput s.mem (s.reg 10#5)) call.message call.fit).2)
      (eth : (readInput out.mem (s.reg 10#5)).chain =
        ethLibChain (readInput s.mem (s.reg 10#5)) call.message.bytes.data) :
      ∃ out events, Scheduled call env events out ∧ events.length ≤ specification.stepBound call ∧ Result call out ∧
        ∀ e ∈ events, ∀ access ∈ specification.accesses e, CallAccess call.scope access := by
    obtain ⟨final, execution, result⟩ := liftResult call env path abi state eth
    refine ⟨final, events, execution, bound, result, ?_⟩
    intro e found access member
    obtain ⟨native, inStep, rfl⟩ := List.mem_map.mp (show access ∈ e.map memoryEvent from member)
    exact path.accesses c.permissions e found native inStep
  have len : (messageCount call.serial).toNat = call.message.bytes.size := c.payload_count
  by_cases empty : fill s = 0#64
  · by_cases short : freshCount s = 0#64
    · obtain ⟨_, path, _, cost⟩ := fresh_short_matched c c pub empty short
      obtain ⟨_, abi, data, eth, _⟩ := c.fresh_short_result empty short call.fit
      rw [len] at cost
      exact run path (by omega) abi data eth
    · obtain ⟨_, path, _, cost⟩ := fresh_direct_matched c c pub empty short
      obtain ⟨_, abi, data, eth, _⟩ := c.fresh_direct_result empty short call.fit
      have q : (freshCount call.serial).toNat ≤ call.message.bytes.size := by
        rw [freshCount, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, len]
        exact Nat.div_le_self _ _
      have tail : freshResidual call.serial < 128 := Nat.mod_lt _ (by decide)
      exact run path (by omega) abi data eth
  · by_cases short : (fill s).toNat + call.message.bytes.size < 128
    · obtain ⟨_, path, _, cost⟩ := partial_refill_matched c c pub empty short
      obtain ⟨_, abi, data, eth, _⟩ := c.partial_refill_result empty short call.fit
      have take : refillCount call.serial ≤ call.message.bytes.size := (c.refill_result empty).takeFit
      exact run path (by omega) abi data eth
    · have enough := Nat.le_of_not_gt short
      have filled := c.filled_result empty enough
      have q : (filledCount call.serial).toNat ≤ call.message.bytes.size := by
        rw [filledCount, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, filled.remaining]
        exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      have take : refillCount call.serial ≤ call.message.bytes.size := (c.refill_result empty).takeFit
      have tail : filledResidual call.serial < 128 := Nat.mod_lt _ (by decide)
      by_cases aligned : (s.reg 11#5 + BitVec.ofNat 64 (call.message.offset + refillCount s)) &&& 7#64 = 0#64
      · obtain ⟨_, path, _, cost⟩ := aligned_refill_matched c c pub empty enough aligned call.fit call.fit
        obtain ⟨_, abi, data, eth, _⟩ := c.aligned_result empty enough aligned call.fit
        exact run path (by omega) abi data eth
      · obtain ⟨_, path, _, cost⟩ := unaligned_refill_matched c c pub empty enough aligned call.fit call.fit
        obtain ⟨_, abi, data, eth, _⟩ := c.unaligned_result empty enough aligned call.fit
        exact run path (by omega) abi data eth

private theorem timing : specification.Timing := by
  intro base a b ea eb same _
  obtain ⟨events, _, _, ls, lt⟩ := serial_matched a.caller b.caller same a.fit b.fit
  obtain ⟨nextA, outA, ra, sa, _, sysA, _⟩ :=
    ls.scheduleAmbient ea.schedule 0 a.actual a.projected a.machine a.board a.agreement
  obtain ⟨nextB, outB, rb, sb, _, sysB, _⟩ :=
    lt.scheduleAmbient eb.schedule 0 b.actual b.projected b.machine b.board b.agreement
  exact ⟨outA, outB, events, events.length, ⟨⟨nextA, ra, sa, sysA⟩, rfl⟩, ⟨⟨nextB, rb, sb, sysB⟩, rfl⟩⟩

namespace sha512_update

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512_update

end Crypto.SHA512Update.RISCV64
