import Proofs.Ed25519PublicKey.X86CallerPowerMultiply
import Proofs.Ed25519PublicKey.X86CallerPowerProbe
import Proofs.Ed25519PublicKey.X86PowerRoundPublicTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Invert (exponent exponentWord)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem PowerMultiplyMemory.follow {windows root base auth s t} (m : PowerMultiplyMemory base auth s)
    (path : LinkedPath windows root auth s t) (stack : t.regs.get .rsp = s.regs.get .rsp) :
    PowerMultiplyMemory base auth t := by
  obtain ⟨_, trace⟩ := path
  have original := m.mul
  rw [nativeLoaded] at original
  have word := trace.keepsText original m.mulCode
  rw [← nativeLoaded] at word
  have eq : t.regs.get .rsp - 80#64 = s.regs.get .rsp - 80#64 := congrArg (· - 80#64) stack
  exact ⟨trace.keepsText m.image m.code, m.code, word, m.mulCode, stack.symm ▸ m.read,
    stack.symm ▸ m.write, eq.symm ▸ m.scratchRead, eq.symm ▸ m.scratchWrite⟩

def powerMultiplyResult (product : Bool) (s : Cpu) :=
  execute (fieldOperations .mul) (powerMultiplyEntry product s)

set_option maxRecDepth 8192 in
private theorem powerMul_linked {product windows root auth s}
    (mul : CallerPowerMultiply product (imageBase windows root .fieldPower) auth s)
    (live : s.ms = none) :
    LinkedPath windows root auth s (powerMultiplyResult product s) ∧
    (powerMultiplyResult product s).regs.get .rsp = s.regs.get .rsp := by
  cases product
  · obtain ⟨ev, path, _, _, stack, _⟩ := powerFieldCall_linkedTracePublic (windows := windows) (base := root) true
      powerSquareDisplacement mul.args mul.args mul.native mul.native mul.call.canonical mul.call.canonical
      mul.call.live mul.call.live mul.mul mul.mul live live rfl rfl
    exact ⟨⟨ev, path⟩, stack⟩
  · obtain ⟨ev, path, _, _, stack, _⟩ := powerFieldCall_linkedTracePublic (windows := windows) (base := root) false
      powerProductDisplacement mul.args mul.args mul.native mul.native mul.call.canonical mul.call.canonical
      mul.call.live mul.call.live mul.mul mul.mul live live rfl rfl
    exact ⟨⟨ev, path⟩, stack⟩

structure PowerCallerExponent (auth : Authority) (s : Cpu) : Prop where
  readable : FieldReadBytes auth (s.regs.get .r13) 32
  readonly : ∀ j < 32, ¬auth.writable (s.regs.get .r13 + BitVec.ofNat 64 j)
  words : ∀ j : Fin 4, s.mem.readSize .q (s.regs.get .r13 + BitVec.ofNat 64 (8 * j.val)) = exponentWord j.val

theorem PowerCallerExponent.follow {windows root auth s t} (table : PowerCallerExponent auth s)
    (path : LinkedPath windows root auth s t) (ptr : t.regs.get .r13 = s.regs.get .r13) :
    PowerCallerExponent auth t := by
  obtain ⟨_, trace⟩ := path
  refine ⟨ptr.symm ▸ table.readable, ?_, ?_⟩
  · intro j fit
    rw [ptr]
    exact table.readonly j fit
  · intro j
    rw [ptr, ← table.words j, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro k
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun byte : BitVec 8 => some (none, byte))
      (trace.keepsReadOnly _ (table.readonly (8 * j.val + k.val) (by have := j.isLt; have := k.isLt; omega)))

private theorem resultPowerCallPC {product base auth s} (mul : CallerPowerMultiply product base auth s) :
    (powerMultiplyResult product s).rip = base + BitVec.ofNat 64 (powerMultiplySite product + 5) := by
  change _ = _
  rw [show (powerMultiplyResult product s).rip = _ from mul.result.link, mul.native.returnWord, mul.call.site,
    BitVec.add_assoc, ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add]

structure CallerPowerPrefix (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) (i : Fin 255) : Prop where
  square : CallerPowerMultiply false (imageBase windows root .fieldPower) auth s
  probe : CallerPowerProbe (imageBase windows root .fieldPower) auth s i
  path : LinkedPath windows root auth s (powerProbed s)
  state : PowerMultiplyMemory (imageBase windows root .fieldPower) auth (powerProbed s)
  stack : (powerProbed s).regs.get .rsp = s.regs.get .rsp
  counter : (powerProbed s).regs.get .r12 = BitVec.ofNat 64 i.val
  table : (powerProbed s).regs.get .r13 = s.regs.get .r13
  output : (powerProbed s).regs.get .rbx = s.regs.get .rbx

structure CallerPowerSquareStage (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) (i : Fin 255) : Prop where
  square : CallerPowerMultiply false (imageBase windows root .fieldPower) auth s
  path : LinkedPath windows root auth s (powerSquared s)
  memory : PowerMultiplyMemory (imageBase windows root .fieldPower) auth (powerSquared s)
  stack : (powerSquared s).regs.get .rsp = s.regs.get .rsp
  counter : (powerSquared s).regs.get .r12 = BitVec.ofNat 64 i.val
  table : (powerSquared s).regs.get .r13 = s.regs.get .r13
  output : (powerSquared s).regs.get .rbx = s.regs.get .rbx
  live : (powerSquared s).ms = none
  rip : (powerSquared s).rip = imageBase windows root .fieldPower + 116#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem callerPowerSquareStage {windows root auth s} (i : Fin 255)
    (m : PowerMultiplyMemory (imageBase windows root .fieldPower) auth s)
    (pc : s.rip = imageBase windows root .fieldPower + 96#64) (live : s.ms = none)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    CallerPowerSquareStage windows root auth s i := by
  let base := imageBase windows root .fieldPower
  let out := powerMultiplyResult false s
  have shape : powerSquared s = out := rfl
  have square : CallerPowerMultiply false base auth s :=
    callerPowerMultiply_fromMemory (product := false) (s := s) (base := base) (auth := auth) m pc live
  obtain ⟨squared, rsp⟩ := powerMul_linked (product := false) (windows := windows) (root := root) (s := s) square live
  have squarePath : LinkedPath windows root auth s (powerSquared s) := shape.symm ▸ squared
  have preserve (j : Fin 6) : out.regs.get (Crypto.X86_64.savedReg j) = s.regs.get (Crypto.X86_64.savedReg j) :=
    callerPowerMultiply_keeps (product := false) (base := base) (auth := auth) (s := s) square live j
  have tablePtr : (powerSquared s).regs.get .r13 = s.regs.get .r13 := shape.symm ▸ preserve 3
  have index : (powerSquared s).regs.get .r12 = BitVec.ofNat 64 i.val := shape.symm ▸ (preserve 2).trans count
  have output : (powerSquared s).regs.get .rbx = s.regs.get .rbx := shape.symm ▸ preserve 0
  have stack : (powerSquared s).regs.get .rsp = s.regs.get .rsp := shape.symm ▸ rsp
  have after : PowerMultiplyMemory base auth (powerSquared s) := m.follow squarePath stack
  have active : (powerSquared s).ms = none := shape.symm ▸ square.result.live
  have position : (powerSquared s).rip = base + 116#64 := shape.symm ▸ resultPowerCallPC square
  exact ⟨square, squarePath, after, stack, index, tablePtr, output, active, position⟩

theorem knownPowerWord {auth s} (i : Fin 255) (table : PowerCallerExponent auth s) :
    s.mem.readSize .q (powerLimbAddress s i.val) = exponentWord (i.val / 64) :=
  table.words ⟨i.val / 64, by have := i.isLt; omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem callerPowerPrefix {windows root auth s} (i : Fin 255)
    (m : PowerMultiplyMemory (imageBase windows root .fieldPower) auth s)
    (table : PowerCallerExponent auth s)
    (pc : s.rip = imageBase windows root .fieldPower + 96#64) (live : s.ms = none)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    CallerPowerPrefix windows root auth s i := by
  let base := imageBase windows root .fieldPower
  have first := callerPowerSquareStage i m pc live count
  have later : PowerCallerExponent auth (powerSquared s) := table.follow first.path first.table
  have checked := knownPowerWord i later
  have probe : CallerPowerProbe base auth s i :=
    callerPowerProbe_fromMemory i first.memory.image first.memory.code first.rip
      first.live first.counter later.readable checked
  have next : LinkedPath windows root auth (powerSquared s) (powerProbed s) :=
    LinkedPath.fromControlled (windows := windows) (base := root) (routine := .fieldPower) (fun _ => rfl) probe.path
  have exactPath : LinkedPath windows root auth s (powerProbed s) := first.path.trans next
  have registers (r : GPR) (a : r ≠ .rax) (c : r ≠ .rcx) :
      (powerProbed s).regs.get r = (powerSquared s).regs.get r :=
    callerPowerProbe_keeps s i first.live first.counter r a c
  have fullStack : (powerProbed s).regs.get .rsp = s.regs.get .rsp :=
    (registers .rsp (by decide) (by decide)).trans first.stack
  have fullMemory : PowerMultiplyMemory base auth (powerProbed s) := m.follow exactPath fullStack
  exact ⟨first.square, probe, exactPath, fullMemory, fullStack,
    (registers .r12 (by decide) (by decide)).trans first.counter,
    (registers .r13 (by decide) (by decide)).trans first.table,
    (registers .rbx (by decide) (by decide)).trans first.output⟩

structure CallerPowerBeforeLatch (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) (i : Fin 255) : Prop where
  product : takesProduct (imageBase windows root .fieldPower) s →
    CallerPowerMultiply true (imageBase windows root .fieldPower) auth (powerProbed s)
  path : LinkedPath windows root auth s (powerBeforeLatch (imageBase windows root .fieldPower) s)
  text : loaded powerImage (imageBase windows root .fieldPower) (powerBeforeLatch (imageBase windows root .fieldPower) s)
  pc : (powerBeforeLatch (imageBase windows root .fieldPower) s).rip = imageBase windows root .fieldPower + 156#64
  live : (powerBeforeLatch (imageBase windows root .fieldPower) s).ms = none
  stack : (powerBeforeLatch (imageBase windows root .fieldPower) s).regs.get .rsp = s.regs.get .rsp
  counter : (powerBeforeLatch (imageBase windows root .fieldPower) s).regs.get .r12 = BitVec.ofNat 64 i.val
  table : (powerBeforeLatch (imageBase windows root .fieldPower) s).regs.get .r13 = s.regs.get .r13
  output : (powerBeforeLatch (imageBase windows root .fieldPower) s).regs.get .rbx = s.regs.get .rbx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem callerPowerSelected {windows root auth s i} (first : CallerPowerPrefix windows root auth s i)
    (mem : PowerMultiplyMemory (imageBase windows root .fieldPower) auth s) :
    CallerPowerBeforeLatch windows root auth s i := by
  let base := imageBase windows root .fieldPower
  have choose : takesProduct base s → CallerPowerMultiply true base auth (powerProbed s) :=
    fun yes => callerPowerMultiply_fromMemory first.state yes first.probe.live
  by_cases takes : takesProduct base s
  · let product := choose takes
    have shape : powerBeforeLatch base s = powerMultiplyResult true (powerProbed s) := by
      unfold powerBeforeLatch
      rw [if_pos takes]
      rfl
    obtain ⟨path, stack⟩ := powerMul_linked (windows := windows) (root := root) product first.probe.live
    have full := first.path.trans path
    have finalStack := stack.trans first.stack
    have result := mem.follow full finalStack
    exact ⟨choose, shape.symm ▸ full, shape.symm ▸ result.image, shape.symm ▸ resultPowerCallPC product,
      shape.symm ▸ product.result.live, shape.symm ▸ finalStack,
      shape.symm ▸ (callerPowerMultiply_keeps product first.probe.live 2).trans first.counter,
      shape.symm ▸ (callerPowerMultiply_keeps product first.probe.live 3).trans first.table,
      shape.symm ▸ (callerPowerMultiply_keeps product first.probe.live 0).trans first.output⟩
  · have shape : powerBeforeLatch base s = powerProbed s := by unfold powerBeforeLatch; rw [if_neg takes]
    have observed : (powerProbed s).rip = base + 156#64 := by
      by_cases bit : exponent.testBit i.val = true
      · exact False.elim (takes (by simpa only [bit, if_true] using first.probe.pc))
      · simpa only [bit, if_false] using first.probe.pc
    exact ⟨choose, shape.symm ▸ first.path, shape.symm ▸ first.state.image, shape.symm ▸ observed,
      shape.symm ▸ first.probe.live, shape.symm ▸ first.stack, shape.symm ▸ first.counter,
      shape.symm ▸ first.table, shape.symm ▸ first.output⟩

structure CallerPowerRound (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) (i : Fin 255) : Prop where
  placement : PowerRoundPlacement (imageBase windows root .fieldPower) auth s
  path : LinkedPath windows root auth s (powerRound (imageBase windows root .fieldPower) s)
  pc : (powerRound (imageBase windows root .fieldPower) s).rip =
    imageBase windows root .fieldPower + (if 0 < i.val then 96#64 else 162#64)
  live : (powerRound (imageBase windows root .fieldPower) s).ms = none
  stack : (powerRound (imageBase windows root .fieldPower) s).regs.get .rsp = s.regs.get .rsp
  counter : (powerRound (imageBase windows root .fieldPower) s).regs.get .r12 = BitVec.ofNat 64 i.val - 1#64
  table : (powerRound (imageBase windows root .fieldPower) s).regs.get .r13 = s.regs.get .r13
  output : (powerRound (imageBase windows root .fieldPower) s).regs.get .rbx = s.regs.get .rbx

private theorem powerLatch_regs (s : Cpu) (live : s.ms = none)
    (legal : canonical (s.rip - 60#64) = true) :
    (run powerLatchCode s).regs = s.regs.set .r12 (s.regs.get .r12 - 1#64) := by
  let next := step Crypto.X25519.Invert.X86_64.decrement s
  have dec := Crypto.X25519.Invert.X86_64.decrement_effect s live
  have nextLive : next.ms = none := (congrArg Cpu.ms dec).trans live
  change (step ⟨.jcc .ge (-66#64), 2⟩ next).regs = _
  have address : next.rip + 2#64 + (-66#64) = s.rip - 60#64 := by
    rw [show next.rip = _ from congrArg Cpu.rip dec, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  rw [step_jcc _ _ nextLive (fun _ => address.symm ▸ legal)]
  exact congrArg Cpu.regs dec

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem callerPowerRound_fromMemory {windows root auth s} (i : Fin 255)
    (image : PowerMultiplyMemory (imageBase windows root .fieldPower) auth s)
    (exponentTable : PowerCallerExponent auth s)
    (pc : s.rip = imageBase windows root .fieldPower + 96#64) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    CallerPowerRound windows root auth s i := by
  let base := imageBase windows root .fieldPower
  let first := callerPowerPrefix i image exponentTable pc live counter
  let before := callerPowerSelected first image
  let state := powerBeforeLatch base s
  have canonicalPC : canonical (state.rip - 60#64) = true := by
    rw [show state.rip = _ from before.pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact (image.code.code 96 (by decide +kernel)).1
  have control := powerLatch_control state i before.live before.counter canonicalPC
  have grants : observedDataGrants auth powerLatchCode state := by
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have placement : PowerAccess base auth state powerLatchCode :=
    fragmentPlacement_fromText (off := 156) (by decide +kernel) before.pc before.text image.code grants control.2.2
  have path := before.path.trans (LinkedPath.fromScalar (routine := .fieldPower) (fun _ => rfl)
    (MachineSeedPath.fragment placement))
  have next : (powerRound base s).rip = base + (if 0 < i.val then 96#64 else 162#64) := by
    rw [show (powerRound base s).rip = _ from control.1, before.pc]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    split <;> rfl
  have resultRegs : (powerRound base s).regs = state.regs.set .r12 (state.regs.get .r12 - 1#64) :=
    powerLatch_regs state before.live canonicalPC
  have registers (r : GPR) (held : r ≠ .r12) : (powerRound base s).regs.get r = state.regs.get r := by
    rw [resultRegs, Regs.get_set_ne _ _ _ _ (Ne.symm held)]
  have index : (powerRound base s).regs.get .r12 = BitVec.ofNat 64 i.val - 1#64 := by
    rw [resultRegs, Regs.get_set_same, show state.regs.get .r12 = _ from before.counter]
  exact ⟨⟨first.square.args, first.square.call, first.square.mul,
      first.probe.load, first.probe.shift, first.probe.test,
      fun h => (before.product h).args, fun h => (before.product h).call, fun h => (before.product h).mul,
      placement⟩, path, next, control.2.2, control.2.1.trans before.stack, index,
    (registers .r13 (by decide)).trans before.table, (registers .rbx (by decide)).trans before.output⟩

end Crypto.Ed25519.PublicKey.X86_64
