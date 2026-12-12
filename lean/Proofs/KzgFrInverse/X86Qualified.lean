import Models.KzgFrInverseQualifiedImage
import Proofs.KzgFrPow.X86Equal

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.FrPow.X86_64.Inverse

open X86 Crypto.Baseline
open Crypto.Kzg.FrSub (ScalarBytes modulus)
open Crypto.Kzg.FrInverse (decode inverseExponent inverse_power)
open Crypto.Kzg.FrInverse.Qualified (x86Prefix x86PowerDelta x86ExponentDelta)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority)
open Crypto.X86_64 (Event Environment ReportedAccess savedReg)
open Crypto.Poly1305.X86_64 (loaded)
open Crypto.Keccak256 (byteLength fetchBytes DecodedBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset address_delta read8_of_cell)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE ofLE)
open EthLib.Cryptography.Bls (Fr)

def powerBase (base : Val) : Val := base + BitVec.ofInt 64 x86PowerDelta
def exponentBase (base : Val) : Val := base + BitVec.ofNat 64 x86ExponentDelta
def codeArea (base : Val) : Region := ⟨base, 15⟩

def moveResult : Instr := ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩
def setExponent : Instr := ⟨.lea .q .rsi {ripRel := true, disp := BitVec.ofNat 64 (x86ExponentDelta - 10)}, 7⟩
def transfer : Instr := ⟨.jmp (.rel (BitVec.ofInt 64 (x86PowerDelta - 15))), 5⟩

def moved (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rdx (s.regs.get .rsi), rip := s.rip + 3#64}
def located (base : Val) (s : Cpu) : Cpu :=
  {moved s with regs := (moved s).regs.set .rsi (exponentBase base), rip := base + 10#64}
def entered (base : Val) (s : Cpu) : Cpu := {(located base s) with rip := powerBase base}

theorem move_effect (s : Cpu) (live : s.ms = none) : step moveResult s = moved s := by
  exact Crypto.Poly1305.X86_64.move_effect s _ _ live

theorem locate_effect (base : Val) (s : Cpu) (pc : s.rip = base) (live : s.ms = none) :
    step setExponent (moved s) = located base s := by
  have offset : 3#64 + 7#64 + BitVec.ofNat 64 (x86ExponentDelta - 10) =
      BitVec.ofNat 64 x86ExponentDelta := by decide +kernel
  have finalOffset : 10#64 + BitVec.ofNat 64 (x86ExponentDelta - 10) =
      BitVec.ofNat 64 x86ExponentDelta := by decide +kernel
  simp [setExponent, moved, located, exponentBase, step, Cpu.stopped, live, Op.lockIllegal,
    Ea.offset, Cpu.setReg, Cpu.setRip, Value.writeView_q, pc, BitVec.add_assoc, finalOffset]

theorem transfer_effect (base : Val) (s : Cpu) (live : s.ms = none) (target : canonical (powerBase base) = true) :
    step transfer (located base s) = entered base s := by
  have offset : 10#64 + 5#64 + BitVec.ofInt 64 (x86PowerDelta - 15) = BitVec.ofInt 64 x86PowerDelta := by decide +kernel
  have eq : base + 10#64 + 5#64 + BitVec.ofInt 64 (x86PowerDelta - 15) = powerBase base := by
    rw [powerBase, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc 10#64, offset]
  simpa only [transfer, X86.step, Cpu.stopped, located, live, Option.isSome_none, Bool.false_eq_true,
    if_false, eq, entered, Cpu.setRipChecked, target, if_true, Cpu.setRip, moved, Op.lockIllegal, Op.anyLocked, Op.lockable, Bool.false_and]

attribute [local irreducible] powerBase

set_option genSizeOf false in
structure Invocation (base : Val) where
  cpu : Cpu
  pc : cpu.rip = base
  child : X86_64.Invocation (powerBase base)
  childCPU : child.cpu = entered base cpu
  code : loaded x86Prefix base cpu
  codeValid : (codeArea base).Valid
  codeAccess : ∀ i < 15, canonical (base + BitVec.ofNat 64 i) = true ∧ child.authority.executable (base + BitVec.ofNat 64 i)
  codeStack : (codeArea base).Disjoint (totalStack child.cpu)
  codeOutput : (codeArea base).Disjoint (outputArea child.cpu)
  exponent : (exponentAt child.cpu).value = inverseExponent

def scope {base : Val} (c : Invocation base) : BorrowScope where
  shared p := (codeArea base).Contains p ∨ (X86_64.scope (powerBase base) c.child.cpu).shared p
  exclusive := (X86_64.scope (powerBase base) c.child.cpu).exclusive

def resultBytes (entry out : Cpu) : ScalarBytes :=
  toLE 32 (readLimbs out.mem (entry.regs.get .rsi)).value

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : resultBytes c.cpu out = FrInverse.referenceBytes (inputBytes c.cpu)
  canonical : ofLE (resultBytes c.cpu out) < modulus
  decoded : decode (resultBytes c.cpu out) = Fr.inverse (decode (inputBytes c.cpu))
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  status : out.regs.get .rax = 0
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : abiPlatform out = abiPlatform c.cpu
  frame : ∀ p, (scope c).protected p → ¬(scope c).exclusive p → out.mem.read p = c.cpu.mem.read p

inductive Scheduled (base : Val) (authority : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | child {tick s out events} (run : LinkedSchedule (powerBase base) authority env tick s events out) :
      Scheduled base authority env tick s events out
  | inverseStep {tick s out events i}
      (live : s.ms = none)
      (site : ∃ off, Nonempty (DecodedBytes decodeChunk Instr.len x86Prefix 0 off i) ∧
        s.rip = base + BitVec.ofNat 64 off)
      (decoded : decodeChunk (fetchBytes (fun p => UInt8.ofBitVec ((env.memory tick s).read p)) s.rip i.len) = some i)
      (granted : PermittedAccesses authority s i [])
      (later : Scheduled base authority env (tick + 1) (step i {s with mem := env.memory tick s}) events out) :
      Scheduled base authority env tick s ((s.rip, i, []) :: events) out

def prefixEvents (base : Val) : List Event :=
  [(base, moveResult, []), (base + 3#64, setExponent, []), (base + 10#64, transfer, [])]

private theorem access {base : Val} (c : Invocation base) (off : Nat) (i : Instr) (fits : off + i.len ≤ 15)
    (s : Cpu) (pc : s.rip = base + BitVec.ofNat 64 off) :
    CallAccess (scope c) (ReportedAccess s.rip i []) ∧ PermittedAccesses c.child.authority s i [] := by
  have byte (j : Nat) (within : j < i.len) :
      s.rip + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (off + j) := by
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨⟨?_, ?_, fun _ h => h, fun _ h => h⟩, ⟨?_, ?_⟩⟩
  · rintro p (⟨j, within, rfl⟩ | ⟨_, h, _, _⟩)
    · change j < i.len at within
      rw [byte j within]
      exact .inl (.inl (caller_region_contains_offset _ c.codeValid _ (by change off + j < 15; omega)))
    · simp at h
  · rintro _ ⟨_, h, _, _⟩
    simp at h
  · rintro _ ⟨j, within, rfl⟩
    change j < i.len at within
    rw [byte j within]
    exact c.codeAccess _ (by omega)
  · simp

private theorem prefix_step {base : Val} (c : Invocation base) (env : Environment (scope c)) (tick : Nat)
    {s t : Cpu} {off : Nat} {op : Instr}
    (site : DecodedBytes decodeChunk Instr.len x86Prefix 0 off op)
    (fits : off + op.len ≤ 15) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (memory : KeepsBorrowed (scope c) c.cpu.mem.read s.mem.read)
    (effect : step op {s with mem := env.memory tick s} = {t with mem := env.memory tick s}) :
    ∀ {trace out}, Scheduled base c.child.authority env (tick+1) {t with mem := env.memory tick s} trace out →
      Scheduled base c.child.authority env tick s ((s.rip, op, []) :: trace) out := by
  intro trace out rest
  have held := memory.trans (env.keeps tick s)
  have bytes :
      fetchBytes (fun p => UInt8.ofBitVec ((env.memory tick s).read p)) s.rip op.len =
      fetchBytes (fun p => UInt8.ofBitVec (c.cpu.mem.read p)) s.rip op.len := by
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j member
    apply congrArg UInt8.ofBitVec
    apply held
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .inl (.inl (caller_region_contains_offset _ c.codeValid _ (by
      have := List.mem_range.mp member
      change off + j < 15
      omega)))
  refine .inverseStep live ⟨off, ⟨site⟩, pc⟩ (bytes ▸ ?_) (access c off op fits s pc).2 (effect ▸ rest)
  rw [pc]
  exact site.fetch_code c.code

private def moveSite : DecodedBytes decodeChunk Instr.len x86Prefix 0 0 moveResult :=
  ⟨[], #[0x48, 0x89, 0xf2], _, rfl, rfl, by decide +kernel, rfl⟩

private def locateSite : DecodedBytes decodeChunk Instr.len x86Prefix 0 3 setExponent :=
  ⟨[#[0x48, 0x89, 0xf2]], #[0x48, 0x8d, 0x35, 0x13, 0x54, 0x00, 0x00], _, rfl, rfl, by decide +kernel, rfl⟩

private def branchSite : DecodedBytes decodeChunk Instr.len x86Prefix 0 10 transfer :=
  ⟨[#[0x48, 0x89, 0xf2], #[0x48, 0x8d, 0x35, 0x13, 0x54, 0x00, 0x00]],
    #[0xe9, 0xa6, 0xfe, 0xff, 0xff], [], rfl, rfl, by decide +kernel, rfl⟩

private theorem child_protected {base : Val} (c : Invocation base) (p : Val)
    (h : (X86_64.scope (powerBase base) c.child.cpu).protected p) : (scope c).protected p :=
  h.elim (fun h => .inl (.inr h)) Or.inr

private theorem restoreAuthority {base : Val} {a : Authority} {own broader : BorrowScope}
    {env : Environment broader} {tick : Nat} {s t : Cpu} {events : List Event}
    (path : LinkedSchedule base (restrictAuthority own a) env tick s events t) :
    LinkedSchedule base a env tick s events t := by
  induction path with
  | nil => exact .nil _ _
  | step live fetched form grants _ ih => exact .step live fetched form (widen_grant grants) ih

private theorem schedule {base : Val} (c : Invocation base) (env : Environment (scope c)) :
    ∃ out, Scheduled base c.child.authority env 0 c.cpu (prefixEvents base ++ serialEvents c.child.cpu) out ∧
      Result c out ∧ ∀ e ∈ prefixEvents base ++ serialEvents c.child.cpu,
        CallAccess (scope c) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have live : c.cpu.ms = none := by
    have equal := congrArg Cpu.ms c.childCPU
    exact equal.symm.trans c.child.live
  have target : canonical (powerBase base) = true := by
    have h := (c.child.codeAccess .power 0 (by decide +kernel)).1
    simpa [Wrapper.address] using h
  let m₁ := env.memory 0 c.cpu
  let s₁ := {(moved c.cpu) with mem := m₁}
  let m₂ := env.memory 1 s₁
  let s₂ := {(located base c.cpu) with mem := m₂}
  let m₃ := env.memory 2 s₂
  have held₁ : KeepsBorrowed (scope c) c.cpu.mem.read m₁.read := env.keeps 0 c.cpu
  have held₂ : KeepsBorrowed (scope c) c.cpu.mem.read m₂.read := held₁.trans (env.keeps 1 s₁)
  have held₃ : KeepsBorrowed (scope c) c.child.cpu.mem.read m₃.read := by rw [c.childCPU]; exact held₂.trans (env.keeps 2 s₂)
  let run := c.child.serial_trace
  have narrow : ScopedAuthority (scope c) c.child.borrowed.authority := by
    have h := restricted_scope (X86_64.scope (powerBase base) c.child.cpu) c.child.authority
    exact ⟨fun p access => child_protected c p (h.read p access), h.write, fun p access => child_protected c p (h.exec p access)⟩
  obtain ⟨m, tail, held⟩ := run.scheduled env narrow
    (fun r j fit => child_protected c _ (c.child.wrapper_held r j fit))
    (fun j fit => child_protected c _ (c.child.multiply_held j fit)) 3 m₃ held₃
  let out := {(serial c.child.cpu) with mem := m}
  have tailRest := restoreAuthority tail
  have jumpEffect : step transfer {s₂ with mem := env.memory 2 s₂} =
      {entered base c.cpu with mem := env.memory 2 s₂} :=
    transfer_effect base {c.cpu with mem := m₃} live target
  have branch := prefix_step c env 2 (s := s₂) (t := entered base c.cpu) branchSite (by decide) live rfl held₂
    jumpEffect (.child (by rw [← c.childCPU]; exact tailRest))
  have locateEffect : step setExponent {s₁ with mem := env.memory 1 s₁} =
      {located base c.cpu with mem := env.memory 1 s₁} :=
    locate_effect base {c.cpu with mem := m₂} c.pc live
  have locatePC : s₁.rip = base + BitVec.ofNat 64 3 := by
    change c.cpu.rip + 3#64 = _
    rw [c.pc]
  have locate := prefix_step c env 1 (s := s₁) (t := located base c.cpu) locateSite (by decide) live locatePC
    held₁ locateEffect branch
  have start := prefix_step c env 0 (s := c.cpu) (t := moved c.cpu) moveSite (by decide) live (by simpa using c.pc)
    (KeepsBorrowed.refl _ _) (move_effect {c.cpu with mem := m₁} live) locate
  have ran : Scheduled base c.child.authority env 0 c.cpu (prefixEvents base ++ serialEvents c.child.cpu) out := by
    simpa only [prefixEvents, List.cons_append, List.nil_append, c.pc, s₁, s₂, moved, located] using start
  have result := result_of_schedule c.child m (fun p h => held p (child_protected c p h))
  have output : outputBytes c.child.cpu out = resultBytes c.cpu out := by
    simp [outputBytes, outputArea, resultBytes, c.childCPU, entered, located, moved]
  have input : inputBytes c.child.cpu = inputBytes c.cpu := by
    simp [inputBytes, inputArea, c.childCPU, entered, located, moved]
  have exp : exponentValue (exponentBytes c.child.cpu) = inverseExponent := by
    rw [exponentValue, exponentBytes, EthLib.Base.ByteOrder.ofLE_toLE, c.exponent]
    exact Nat.mod_eq_of_lt (by decide +kernel)
  have equivalent : resultBytes c.cpu out = FrInverse.referenceBytes (inputBytes c.cpu) := by
    rw [← output, result.value, FrPow.referenceBytes, exp, input, FrInverse.referenceBytes, inverse_power]
  refine ⟨out, ran, ⟨equivalent, ?_, ?_, ?_, ?_, result.live, result.status, ?_, ?_, ?_⟩, ?_⟩
  · rw [← output, result.value]
    exact reference_canonical _ _
  · rw [← output, result.value, reference_decoded, exp, input, inverse_power]
  · rw [result.pc, c.childCPU]; rfl
  · rw [result.stack, c.childCPU]; rfl
  · intro i
    rw [result.saved i, c.childCPU]
    fin_cases i <;> rfl
  · rw [result.platform, c.childCPU]; rfl
  · intro p heldHere outside
    exact (held p heldHere).trans ((read8_of_cell p (c.child.finish_result.frame p
      (fun h => outside (.inl h)) (fun h => outside (.inr h)))).trans (by rw [c.childCPU]; rfl))
  · intro e member
    rcases List.mem_append.mp member with inverseStep | suffix
    · simp only [prefixEvents, List.mem_cons, List.not_mem_nil, or_false] at inverseStep
      rcases inverseStep with rfl | rfl | rfl
      · exact (access c 0 moveResult (by decide) {c.cpu with rip := base} (by simp)).1
      · exact (access c 3 setExponent (by decide) {c.cpu with rip := base + 3#64} rfl).1
      · exact (access c 10 transfer (by decide) s₂ rfl).1
    · exact run.borrowed_accesses narrow _ suffix

def stepBound : Nat := X86_64.stepBound + 3

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment c := Environment (scope c)
  Profile := fun _ => Unit
  scope := scope
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env events out => Scheduled base c.child.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    Scheduled base c.child.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun a b => PublicCall a.child b.child

namespace kzg_fr_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun timed => timed.1)
  · intro base c env
    obtain ⟨out, path, result, owned⟩ := schedule c env
    refine ⟨out, _, path, ?_, result, fun e hit access member => (List.mem_singleton.mp member).symm ▸ owned e hit⟩
    have bound := serial_bound c.child.cpu
    change (prefixEvents base ++ serialEvents c.child.cpu).length ≤ stepBound
    simp only [List.length_append, prefixEvents, List.length_cons, List.length_nil, stepBound]
    omega
  · intro base a b envA envB same _
    obtain ⟨outA, runA, _, _⟩ := schedule a envA
    obtain ⟨outB, runB, _, _⟩ := schedule b envB
    rw [← trace_public same] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

end kzg_fr_inverse
end Crypto.Kzg.FrPow.X86_64.Inverse

namespace Crypto.Kzg.FrInverse.Qualified.X86_64.kzg_fr_inverse

theorem equal : Crypto.Baseline.Stateless.Equal Crypto.Kzg.FrPow.X86_64.Inverse.kzg_fr_inverse.requirements :=
  Crypto.Kzg.FrPow.X86_64.Inverse.kzg_fr_inverse.equal

#print axioms equal

end Crypto.Kzg.FrInverse.Qualified.X86_64.kzg_fr_inverse
