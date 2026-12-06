import Proofs.Ed25519FePow.X86Linked
import Proofs.Ed25519PublicKey.X86CallerPowerRound

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (address_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (MachineSeedPath)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey.X86_64 (BoundPowerMultiply PowerMultiplyMemoryFor callerPowerMultiply_keeps
  callerPowerProbe_keeps fieldOperations field_replays fragmentPlacement_fromText nativeLoaded
  powerBeforeLatch powerLatchCode powerLatch_control powerLimbAddress powerMultiplyEntry powerMultiplyResult
  powerMultiplySite powerMultiplyArguments powerProbed powerRound powerSquared takesProduct)

abbrev LoopMemory := PowerMultiplyMemoryFor powerImage

def loopAuthority (auth : Authority) (sp : Val) : Authority :=
  {auth with writable := fun p => auth.writable p ∧ (p - (sp - 80#64)).toNat < 144}

theorem restrict_memory {base auth s} (m : LoopMemory base auth s) :
    LoopMemory base (loopAuthority auth (s.regs.get .rsp)) s := by
  have code {image address} (source : CodeAuthority image address auth) :
      CodeAuthority image address (loopAuthority auth (s.regs.get .rsp)) :=
    ⟨source.code, fun p x w => source.separate p x w.1⟩
  refine ⟨m.image, code m.code, m.mul, code m.mulCode, m.read, ?_, m.scratchRead, ?_⟩
  · intro j fit
    have permit := m.write j fit
    refine ⟨permit.1, permit.2, ?_⟩
    have addr : s.regs.get .rsp + BitVec.ofNat 64 j =
        (s.regs.get .rsp - 80#64) + BitVec.ofNat 64 (80 + j) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 80 = 80#64 from rfl, BitVec.sub_add_cancel]
    rw [addr, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro j fit
    have permit := m.scratchWrite j fit
    refine ⟨permit.1, permit.2, ?_⟩
    rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

theorem memory_after {base auth s t} (m : LoopMemory base auth s) (path : LinkedPath base auth s t)
    (stack : t.regs.get .rsp = s.regs.get .rsp) : LoopMemory base auth t := by
  obtain ⟨_, trace⟩ := path
  have original := m.mul
  rw [nativeLoaded] at original
  have stable := trace.keeps_text original m.mulCode
  rw [← nativeLoaded] at stable
  have eq : t.regs.get .rsp - 80#64 = s.regs.get .rsp - 80#64 := congrArg (· - 80#64) stack
  exact ⟨trace.keeps_text m.image m.code, m.code, stable, m.mulCode, stack.symm ▸ m.read,
    stack.symm ▸ m.write, eq.symm ▸ m.scratchRead, eq.symm ▸ m.scratchWrite⟩

structure ExponentTable (auth : Authority) (s : Cpu) (e : Nat) : Prop where
  readable : Crypto.Ed25519.PublicKey.X86_64.FieldReadBytes auth (s.regs.get .r13) 32
  readonly : ∀ j < 32, ¬auth.writable (s.regs.get .r13 + BitVec.ofNat 64 j)
  words : ∀ j : Fin 4, s.mem.readSize .q (s.regs.get .r13 + BitVec.ofNat 64 (8 * j.val)) = exponentWord e j.val

theorem ExponentTable.follow {base auth s t e} (table : ExponentTable auth s e)
    (path : LinkedPath base auth s t) (ptr : t.regs.get .r13 = s.regs.get .r13) : ExponentTable auth t e := by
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
      (trace.keeps_unwritable _ (table.readonly (8 * j.val + k.val) (by have := j.isLt; have := k.isLt; omega)))

private theorem multiply_path {product base auth s} (proof : BoundPowerMultiply powerImage product base auth s) :
    LinkedPath base auth s (powerMultiplyResult product s) :=
  (show PowerPath base auth s _ from .fragment (MachineSeedPath.fragment proof.args)).linked.trans
    ((LinkedPath.from_call proof.native).trans
      (LinkedPath.from_multiplier (field_replays .mul _ _ _ proof.mul)))

private theorem multiply_stack {product base auth s} (proof : BoundPowerMultiply powerImage product base auth s)
    (live : s.ms = none) : (powerMultiplyResult product s).regs.get .rsp = s.regs.get .rsp := by
  have callStack := powerMultiplyArguments product s live
  rw [show (powerMultiplyResult product s).regs.get .rsp = _ from proof.result.stack,
    proof.native.stack, callStack.2.2.2.1, BitVec.sub_add_cancel]

theorem multiply_return {product base auth s} (proof : BoundPowerMultiply powerImage product base auth s) :
    (powerMultiplyResult product s).rip = base + BitVec.ofNat 64 (powerMultiplySite product + 5) := by
  rw [show (powerMultiplyResult product s).rip = _ from proof.result.link, proof.native.returnWord,
    proof.call.site, BitVec.add_assoc, ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add]

structure ProbeRun (base : Val) (auth : Authority) (s : Cpu) (i : Fin 255) (e : Nat) : Prop where
  square : BoundPowerMultiply powerImage false base auth s
  probe : ProbePlacement base auth s i e
  squareIndex : (powerSquared s).regs.get .r12 = BitVec.ofNat 64 i.val
  tableWord : (powerSquared s).mem.readSize .q (powerLimbAddress (powerSquared s) i.val) =
    exponentWord e (i.val / 64)
  path : LinkedPath base auth s (powerProbed s)
  memory : LoopMemory base auth (powerProbed s)
  stack : (powerProbed s).regs.get .rsp = s.regs.get .rsp
  counter : (powerProbed s).regs.get .r12 = BitVec.ofNat 64 i.val
  table : (powerProbed s).regs.get .r13 = s.regs.get .r13
  output : (powerProbed s).regs.get .rbx = s.regs.get .rbx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem run_probe {base auth s e} (i : Fin 255) (m : LoopMemory base auth s)
    (table : ExponentTable auth s e) (pc : s.rip = base + 96#64) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) : ProbeRun base auth s i e := by
  have square := multiply_from_memory (product := false) m pc live
  have ran : LinkedPath base auth s (powerSquared s) :=
    multiply_path (product := false) (base := base) (auth := auth) (s := s) square
  have stack : (powerSquared s).regs.get .rsp = s.regs.get .rsp :=
    multiply_stack (product := false) (s := s) square live
  have after := memory_after m ran stack
  have kept := callerPowerMultiply_keeps square live
  have exponent := table.follow ran (kept 3)
  have value := exponent.words ⟨i.val / 64, by have := i.isLt; omega⟩
  have atIndex := (kept 2).trans index
  have active : (powerSquared s).ms = none := square.result.live
  have position : (powerSquared s).rip = base + 116#64 :=
    multiply_return (product := false) (s := s) square
  have probe := probe_from_memory (s := s) i e after.image after.code position active atIndex exponent.readable value
  have path := ran.trans probe.path.linked
  have preserve (r : GPR) (a : r ≠ .rax) (b : r ≠ .rcx) :=
    callerPowerProbe_keeps s i active atIndex r a b
  have localSP := (preserve .rsp (by decide) (by decide)).trans stack
  exact ⟨square, probe, atIndex, value, path, memory_after m path localSP, localSP,
    (preserve .r12 (by decide) (by decide)).trans atIndex,
    (preserve .r13 (by decide) (by decide)).trans (kept 3),
    (preserve .rbx (by decide) (by decide)).trans (kept 0)⟩

structure Selected (base : Val) (auth : Authority) (s : Cpu) (i : Fin 255) : Prop where
  product : takesProduct base s → BoundPowerMultiply powerImage true base auth (powerProbed s)
  path : LinkedPath base auth s (powerBeforeLatch base s)
  text : loaded powerImage base (powerBeforeLatch base s)
  pc : (powerBeforeLatch base s).rip = base + 156#64
  live : (powerBeforeLatch base s).ms = none
  stack : (powerBeforeLatch base s).regs.get .rsp = s.regs.get .rsp
  counter : (powerBeforeLatch base s).regs.get .r12 = BitVec.ofNat 64 i.val
  table : (powerBeforeLatch base s).regs.get .r13 = s.regs.get .r13
  output : (powerBeforeLatch base s).regs.get .rbx = s.regs.get .rbx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem run_selected {base auth s i e} (before : ProbeRun base auth s i e) :
    Selected base auth s i := by
  have call (chosen : takesProduct base s) := multiply_from_memory (product := true) before.memory chosen before.probe.live
  by_cases takes : takesProduct base s
  · let product := call takes
    have shape : powerBeforeLatch base s = powerMultiplyResult true (powerProbed s) := by
      unfold powerBeforeLatch
      rw [if_pos takes]
      rfl
    have path := before.path.trans (multiply_path product)
    have stack := (multiply_stack product before.probe.live).trans before.stack
    have slots := memory_after before.memory (multiply_path product) (multiply_stack product before.probe.live)
    have keeps := callerPowerMultiply_keeps product before.probe.live
    exact ⟨call, shape.symm ▸ path, shape.symm ▸ slots.image, shape.symm ▸ multiply_return product,
      shape.symm ▸ product.result.live, shape.symm ▸ stack,
      shape.symm ▸ (keeps 2).trans before.counter, shape.symm ▸ (keeps 3).trans before.table,
      shape.symm ▸ (keeps 0).trans before.output⟩
  · have shape : powerBeforeLatch base s = powerProbed s := by unfold powerBeforeLatch; rw [if_neg takes]
    have returned : (powerProbed s).rip = base + 156#64 := by
      by_cases bit : e.testBit i.val = true
      · exact False.elim (takes (by simpa only [bit, if_true] using before.probe.pc))
      · simpa only [bit, if_false] using before.probe.pc
    exact ⟨call, shape.symm ▸ before.path, shape.symm ▸ before.memory.image, shape.symm ▸ returned,
      shape.symm ▸ before.probe.live, shape.symm ▸ before.stack, shape.symm ▸ before.counter,
      shape.symm ▸ before.table, shape.symm ▸ before.output⟩

end Crypto.Ed25519.FePow.X86_64
