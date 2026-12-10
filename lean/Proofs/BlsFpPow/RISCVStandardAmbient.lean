import Proofs.BlsFpPow.RISCVStandardEqual
import Proofs.BlsFpSqrt.RISCVStandardPowerView

set_option maxRecDepth 20000
set_option maxHeartbeats 500000

namespace Crypto.BlsFpPow.RISCV64.Standard.Ambient

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr CPU Reg Memory Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpSqrt.ARM64.Restricted
  (view restrictMem restricted_scope restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem view_pc view_register)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_power)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  wrapper : Code base cpu
  product : Crypto.Poly1305.RISCV64.loaded Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) cpu
  wrapperPlacement : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base cpu.mem
  childPlacement : ChunkCodePlacement Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) cpu.mem
  codeAligned : base.toNat % 2 = 0
  childAligned : (calleeBase base).toNat % 2 = 0
  linkAligned : (cpu.reg 1#5).toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackAvailable : 1008 ≤ (cpu.reg 2#5).toNat
  stackRAM : RAMWindow (fullStack cpu).base 1008
  input : Window (inputArea cpu)
  output : Window (outputArea cpu)
  exponent : Window (exponentArea cpu)
  pool : Window (poolArea base)
  one : Window (oneArea base)
  aliases : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (fullStack cpu).Disjoint (inputArea cpu)
  stackOutput : (fullStack cpu).Disjoint (outputArea cpu)
  stackExponent : (fullStack cpu).Disjoint (exponentArea cpu)
  stackPool : (fullStack cpu).Disjoint (poolArea base)
  stackOne : (fullStack cpu).Disjoint (oneArea base)
  outputExponent : (outputArea cpu).Disjoint (exponentArea cpu)
  outputPool : (outputArea cpu).Disjoint (poolArea base)
  outputOne : (outputArea cpu).Disjoint (oneArea base)
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  readableInput : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  readableExponent : ∀ p, (exponentArea cpu).Contains p → cpu.mem.canRead p 1 = true
  readablePool : ∀ p, (poolArea base).Contains p → cpu.mem.canRead p 1 = true
  readableOne : ∀ p, (oneArea base).Contains p → cpu.mem.canRead p 1 = true
  readableStack : ∀ p, (fullStack cpu).Contains p → cpu.mem.canRead p 1 = true
  writableStack : ∀ p, (fullStack cpu).Contains p → cpu.mem.canWrite p 1 = true
  writableOutput : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  matchingPool : readLimbs cpu.mem (poolArea base).base = modulusWords
  matchingInverse : cpu.mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  matchingOne : (readLimbs cpu.mem (oneArea base).base).value = montgomeryOne
  canonical : (readLimbs cpu.mem (inputArea cpu).base).value < modulus

private theorem scope_view (base : Addr) (sc : BorrowScope) (s : CPU) :
    scope base (view sc s) = scope base s := rfl

private theorem readLimbs_view (sc : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    readLimbs (restrictMem sc m) p = readLimbs m p := by
  simp only [readLimbs, restricted_read64]

private theorem clip_placement {sc : BorrowScope} {m : Arm64.Memory} {p : Addr} {bytes : List (Array UInt8)}
    (placed : ChunkCodePlacement bytes p m)
    (held : ∀ i < byteLength bytes + 2, sc.protected (p + BitVec.ofNat 64 i)) :
    ChunkCodePlacement bytes p (restrictMem sc m) := by
  exact ⟨placed.window, (restricted_exec held).trans placed.executable, placed.packed⟩

private theorem clip_read {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : sc.protected p) (grant : m.canRead p 1 = true) : (restrictMem sc m).canRead p 1 = true := by
  have each : ∀ i < 1, sc.protected (p + BitVec.ofNat 64 i) := by
    intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_read each).trans grant

private theorem clip_write {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : sc.exclusive p) (grant : m.canWrite p 1 = true) : (restrictMem sc m).canWrite p 1 = true := by
  have each : ∀ i < 1, sc.exclusive (p + BitVec.ofNat 64 i) := by
    intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_write each).trans grant

private theorem code_held {base : Addr} (c : Call base) : CodeHeld base (scope base c.cpu).protected := by
  constructor
  · intro i hi
    exact .inl (.inl (caller_region_contains_offset (wrapperArea base) c.wrapperPlacement.window.noWrap i hi))
  · intro i hi
    exact .inl (.inr (.inl (caller_region_contains_offset (childArea base) c.childPlacement.window.noWrap i hi)))

private noncomputable def clipped {base : Addr} (c : Call base) : Invocation base := by
  refine {
    cpu := view (scope base c.cpu) c.cpu
    pc := c.pc
    codeAligned := c.codeAligned
    childAligned := c.childAligned
    linkAligned := c.linkAligned
    stackAligned := c.stackAligned
    stackAvailable := c.stackAvailable
    stackRAM := c.stackRAM
    input := c.input
    output := c.output
    exponent := c.exponent
    pool := c.pool
    one := c.one
    aliases := c.aliases
    stackInput := c.stackInput
    stackOutput := c.stackOutput
    stackExponent := c.stackExponent
    stackPool := c.stackPool
    stackOne := c.stackOne
    outputExponent := c.outputExponent
    outputPool := c.outputPool
    outputOne := c.outputOne
    separated := c.separated
    wrapper := ?_
    product := ?_
    wrapperPlacement := ?_
    childPlacement := ?_
    readableInput := ?_
    readableExponent := ?_
    readablePool := ?_
    readableOne := ?_
    readableStack := ?_
    writableStack := ?_
    writableOutput := ?_
    matchingPool := ?_
    matchingInverse := ?_
    matchingOne := ?_
    canonical := ?_
    permissions := ?_ }
  · intro i hi
    simpa only [view_mem, restricted_read8] using c.wrapper i hi
  · intro i hi
    simpa only [view_mem, restricted_read8] using c.product i hi
  · exact clip_placement c.wrapperPlacement (code_held c).wrapper
  · exact clip_placement c.childPlacement (code_held c).product
  · intro p h
    exact clip_read (sc := scope base c.cpu) (.inl (.inr (.inr (.inr (.inr (.inr ⟨h, fun out => c.aliases p ⟨out, h⟩⟩))))))
      (c.readableInput p h)
  · intro p h
    exact clip_read (sc := scope base c.cpu) (.inl (.inr (.inr (.inr (.inr (.inl h)))))) (c.readableExponent p h)
  · intro p h
    exact clip_read (sc := scope base c.cpu) (.inl (.inr (.inr (.inl h)))) (c.readablePool p h)
  · intro p h
    exact clip_read (sc := scope base c.cpu) (.inl (.inr (.inr (.inr (.inl h))))) (c.readableOne p h)
  · intro p h
    exact clip_read (sc := scope base c.cpu) (.inr (.inr h)) (c.readableStack p h)
  · intro p h
    exact clip_write (sc := scope base c.cpu) (.inr h) (c.writableStack p h)
  · intro p h
    exact clip_write (sc := scope base c.cpu) (.inl h) (c.writableOutput p h)
  · simpa only [view_mem, readLimbs_view] using c.matchingPool
  · simpa only [view_mem, restricted_read64] using c.matchingInverse
  · simpa only [view_mem, readLimbs_view] using c.matchingOne
  · simpa only [view_mem, readLimbs_view, inputArea, view_register] using c.canonical
  · exact restricted_scope _ _

def Call.exponentWords {base : Addr} (c : Call base) :=
  readLimbs c.cpu.mem (exponentArea c.cpu).base

structure SamePublic {base : Addr} (a b : Call base) : Prop where
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  input : a.cpu.reg 10#5 = b.cpu.reg 10#5
  output : a.cpu.reg 12#5 = b.cpu.reg 12#5
  exponent : a.cpu.reg 11#5 = b.cpu.reg 11#5
  value : a.exponentWords.value = b.exponentWords.value
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5

structure Call.Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1

def stackBound : Nat := 1008

structure CallResult {base : Addr} (c : Call base) (out : CPU) : Prop where
  status : out.reg 10#5 = 0#64
  output : resultBytes c.cpu out = reference (inputBytes c.cpu) (encoded c.exponentWords)
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

def SailExecution {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailPath env.schedule 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

def Scheduled {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  SailExecution c env events out ∧
    ∃ serial, Native base c.cpu events serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

private theorem decode_encoded (words : Words) : ofLE (encoded words) = words.value := by
  rw [encoded, ofLE_toLE]
  exact Nat.mod_eq_of_lt words.value_lt

private theorem exponent_view {base : Addr} (c : Call base) : (clipped c).exponentWords = c.exponentWords := by
  change readLimbs (view (scope base c.cpu) c.cpu).mem (exponentArea c.cpu).base = _
  simpa only [view_mem, Call.exponentWords] using readLimbs_view (scope base c.cpu) c.cpu.mem (exponentArea c.cpu).base

private theorem ambient_run {base : Addr} (c : Call base) (env : c.Environment)
    {small : CPU} {events : List (List Access)} (path : Native base (clipped c).cpu events small)
    (result : SerialResult (clipped c) small) :
    ∃ out, Scheduled c env events out ∧ CallResult c out ∧
      ∀ e ∈ events, ∀ a ∈ e.map memoryEvent, CallAccess (scope base c.cpu) a := by
  have initial : (clipped c).cpu = view (scope base c.cpu) c.cpu := rfl
  have rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
    simpa only [initial, scope_view] using path.borrowed (clipped c).permissions
  obtain ⟨serial, full, same, frame⟩ := restore_power path c.cpu initial
  obtain ⟨out, walk, agree⟩ := full.schedule env.schedule (code_held c) rights 0 c.cpu (BorrowAgreement.refl _ _)
  obtain ⟨final, sail, state, system⟩ := walk.to_sail ⟨code_held c, env.ram⟩ rights env.board env.initial
  have reads : ReadSame out.mem serial.mem (outputArea c.cpu) :=
    fun p here => (agree.memory p (.inr (.inl here))).symm
  have limbs := reads.limbs c.output.extent (by change 48 ≤ 48; decide)
  have reg (r : Reg) : out.reg r = small.reg r := by
    rw [same, view_register]
    simp only [CPU.reg, agree.registers]
  refine ⟨out, ⟨⟨final, sail, state, system⟩, serial, full, frame⟩,
    ⟨(reg _).trans result.status, ?_, agree.pc.symm.trans ?_, (reg _).trans result.stack,
      fun i => (reg _).trans (result.saved i), fun r hr => (reg r).trans (result.platform r hr),
      fun p held away => (agree.memory p held).symm.trans (frame p away)⟩, ?_⟩
  · have output := result.output
    rw [same] at output
    change (readLimbs (restrictMem (scope base c.cpu) serial.mem) (outputArea c.cpu).base).value = _ at output
    rw [readLimbs_view] at output
    unfold resultBytes
    rw [limbs]
    change toLE 48 (readLimbs serial.mem (outputArea c.cpu).base).value = _
    rw [output]
    unfold reference inputBytes exponentValue
    rw [decode_encoded, decode_encoded]
    unfold tableValue
    simp only [exponent_view, inputFp, initial, view_mem, inputArea, view_register, readLimbs_view]
  · have pc := result.pc
    rwa [same, view_pc] at pc
  · intro e he a ha
    obtain ⟨access, member, rfl⟩ := List.mem_map.mp ha
    exact rights e he access member

private theorem paired {base : Addr} {a b : Call base} (pub : SamePublic a b) :
    ∃ outA outB events, events.length ≤ instructionBound ∧
      Native base (clipped a).cpu events outA ∧ Native base (clipped b).cpu events outB ∧
      SerialResult (clipped a) outA ∧ SerialResult (clipped b) outB :=
  Standard.paired ⟨pub.stack, pub.input, pub.output, pub.exponent,
    by rw [exponent_view, exponent_view]; exact pub.value, pub.link⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := CallResult
  stepBound := fun _ => instructionBound
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace bls_fp_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    have self : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, events, count, path, _, value, _⟩ := paired self
    obtain ⟨out, run, result, owned⟩ := ambient_run c env path value
    exact ⟨out, events, run, count, result, owned⟩
  · intro base a b envA envB same _
    obtain ⟨_, _, events, _, pathA, pathB, valueA, valueB⟩ := paired same
    obtain ⟨outA, runA, _, _⟩ := ambient_run a envA pathA valueA
    obtain ⟨outB, runB, _, _⟩ := ambient_run b envB pathB valueB
    exact ⟨outA, outB, events, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp_pow
end Crypto.BlsFpPow.RISCV64.Standard.Ambient
