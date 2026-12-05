import Proofs.KzgRootsOfUnity.RISCVPowerInvoke
import Proofs.KzgRootsOfUnity.ExponentValue
import Proofs.KzgFrPow.RISCVTraceBound
import Proofs.KzgFrPow.RISCVPublic

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.Kzg.FrInverse (encodeValue decode_encodeValue)
open Crypto.Kzg.FrInverse.RISCV64 (framed)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

structure RootValue (base : Addr) (s t : CPU) (order : Nat) : Prop where
  path : ∃ events : List (List Access), events.length ≤ 1210 + Crypto.Kzg.FrPow.RISCV64.serialBound ∧ LinkedReplay base s events t
  pc : t.pc = base + 0x92#64
  stack : t.reg 2#5 = locals s
  table : t.reg 9#5 = s.reg 10#5
  orderReg : t.reg 18#5 = BitVec.ofNat 64 order
  value : (readLimbs t.mem (locals s + 32#64)).value = encodeValue (root order)
  saves : ∀ p, (savedArea s).Contains p → t.mem.cells p = (framed 64 s).mem.cells p

private theorem point_exponent {s t : CPU} {base : Addr} {order : Nat}
    (args : PowerArgs s t base order) :
    (Crypto.Kzg.FrPow.RISCV64.exponentAt t).value = exponent order := by
  apply exponent_value_eq
  · exact (readLimbs t.mem (Crypto.Kzg.FrPow.RISCV64.exponentInput t).base).value_lt
  · intro i within
    have exactWord := Crypto.Kzg.FrPow.RISCV64.exponent_at_word t ⟨i, within⟩
    change t.mem.read64 (t.reg 12#5 + BitVec.ofNat 64 (8 * i)) = _ at exactWord
    rw [args.exponentPtr] at exactWord
    exact exactWord.symm.trans (args.exponentValue ⟨i, within⟩)

private theorem point_value {s t : CPU} {base : Addr} {order : Nat} (args : PowerArgs s t base order) :
    Crypto.Kzg.FrPow.RISCV64.answer t = encodeValue (root order) := by
  rw [Crypto.Kzg.FrPow.RISCV64.answer, point_exponent args, Crypto.Kzg.FrPow.RISCV64.originalFr]
  change encodeValue (EthLib.Cryptography.Bls.Fr.powNat
    (Crypto.Kzg.FrInverse.decodeValue (readLimbs t.mem (t.reg 11#5)).value) (exponent order)) = _
  rw [args.input, args.generatorValue, decode_encodeValue]
  rfl

def powerCode := preparePower ++ [nearCall riscvPowerDelta riscvPowerCall]

def powerCallEvents (base : Addr) := fetches base [(0x88, 2), (0x8a, 2), (0x8c, 2), (0x8e, 4)]

theorem power_call_events {s : CPU} {base : Addr} (pc : s.pc = base + 0x88#64) :
    observations powerCode s = powerCallEvents base := by
  change [[Access.fetch s.pc 2], [.fetch (s.pc + 2#64) 2], [.fetch (s.pc + 2#64 + 2#64) 2],
    [.fetch (s.pc + 2#64 + 2#64 + 2#64) 4]] = _
  simp only [pc, BitVec.add_assoc]
  rfl

structure PowerSegment (base : Addr) (s g t : CPU) (order : Nat) : Prop where
  path : LinkedReplay base g
      (powerCallEvents base ++ Crypto.Kzg.FrPow.RISCV64.serialEvents (runCode powerCode g)) t
  args : PowerArgs s (runCode powerCode g) base order
  call : ∃ native : Crypto.Kzg.FrPow.RISCV64.Invocation (powerAnchor base) (fun _ => scope base s order),
    native.cpu = runCode powerCode g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem root_value_segment {base : Addr} {s g : CPU} {order : Nat} (c : Invocation base s order)
    (setup : Setup base s g order) : ∃ t, RootValue base s t order ∧ PowerSegment base s g t order := by
  obtain ⟨_, setupBound, path⟩ := setup.path
  let code := powerCode
  let before := runCode code g
  have call := call_power_effect setup.pc
  have branch := fragment_replay fragment_starts.2.2.2.2.1 setup.pc (path.keeps_code c.code)
    (path.keep_fetch c.root_fetch) (by exact ⟨rfl, rfl, rfl, rfl, trivial⟩)
  have begins := path.append branch
  have args : PowerArgs s before base order := {
    pc := call.pc
    link := call.link
    stack := call.stack.trans setup.stack
    output := call.destination.trans (congrArg (· + 32#64) setup.stack)
    input := call.input.trans (congrArg (· + 32#64) setup.stack)
    exponentPtr := call.exponent.trans setup.stack
    generatorValue := by
      change (readLimbs before.mem _).value = _
      rw [show before.mem = g.mem from call.memory]
      exact setup.value
    exponentValue := by
      intro i
      rw [show before.mem = g.mem from call.memory]
      exact setup.exponent i
  }
  obtain ⟨pow, same⟩ := power_invocation c begins args
  obtain ⟨codePath, result⟩ := pow.serial_result
  have linked := of_power codePath
  rw [same] at linked
  have untilReturn := begins.append linked
  have kept (reg : Reg) (check : code.all (fun op => !(op.registerTarget == some reg)) = true) :
      before.reg reg = g.reg reg := kept_register _ g _ check
  have values := result.result
  have returned := result.pc
  have stack := result.stack
  have reg9 := result.saved (2 : Fin 13)
  have reg18 := result.saved (3 : Fin 13)
  have noStore := result.frame
  rw [same] at values returned stack reg9 reg18 noStore
  have tail := branch.append linked
  have callTrace := power_call_events setup.pc
  unfold powerCode at callTrace
  rw [callTrace] at tail
  refine ⟨_, ⟨⟨_, ?_, untilReturn⟩, returned.trans args.link, stack.trans args.stack, ?_, ?_, ?_, ?_⟩,
    ⟨tail, args, pow, same⟩⟩
  · simp only [List.length_append, observations_length]
    have child := Crypto.Kzg.FrPow.RISCV64.serial_events_bound pow.cpu
    rw [same] at child
    have wrapperCount : code.length ≤ 10 := by decide +kernel
    simp only [code, powerCode, List.length_append] at wrapperCount
    omega
  · exact reg9.trans ((kept 9#5 (by decide +kernel)).trans setup.table)
  · exact reg18.trans ((kept 18#5 (by decide +kernel)).trans setup.orderReg)
  · change (readLimbs _ (before.reg 10#5)).value = _ at values
    rw [args.output] at values
    exact values.trans (point_value args)
  · intro p member
    have stackPlace : Crypto.Kzg.FrPow.RISCV64.totalStack before = regionSlice (stackArea s) 0 256 := by
      change (⟨before.reg 2#5 - 256#64, 256⟩ : Region) = _
      rw [args.stack]
      exact power_stack_slice s
    have destPlace : Crypto.Kzg.FrPow.RISCV64.resultArea before = regionSlice (stackArea s) 288 32 := by
      change (⟨before.reg 10#5, 32⟩ : Region) = _
      rw [args.output]
      exact point_slice s
    have outsideStack : ¬(Crypto.Kzg.FrPow.RISCV64.totalStack before).Contains p := by
      rw [stackPlace]
      exact fun written => regionSlices_disjoint _ _ _ _ _ c.stack_valid
        (by change 0 + 256 ≤ 320; decide) (by change 320 + 104 ≤ 432; decide) p ⟨written, member⟩
    have outsideResult : ¬(Crypto.Kzg.FrPow.RISCV64.resultArea before).Contains p := by
      rw [destPlace]
      exact fun written => regionSlices_disjoint _ _ _ _ _ c.stack_valid
        (by change 288 + 32 ≤ 320; decide) (by change 320 + 104 ≤ 432; decide) p ⟨written, member⟩
    exact (noStore p outsideStack outsideResult).trans
      ((congrArg (fun m : Arm64.Memory => m.cells p) call.memory).trans (setup.saves p member))

theorem root_value {base : Addr} {s g : CPU} {order : Nat} (c : Invocation base s order)
    (setup : Setup base s g order) : ∃ t, RootValue base s t order := by
  obtain ⟨t, actual, _⟩ := root_value_segment c setup
  exact ⟨t, actual⟩

theorem power_paired {base : Addr} {s t g h u v : CPU} {order : Nat}
    (a : PowerSegment base s g u order) (b : PowerSegment base t h v order)
    (stack : s.reg 2#5 = t.reg 2#5) :
    ∃ events : List (List Access), LinkedReplay base g events u ∧ LinkedReplay base h events v := by
  obtain ⟨left, leftAt⟩ := a.call
  obtain ⟨right, rightAt⟩ := b.call
  have slots : locals s = locals t := congrArg (· - 176#64) stack
  have same : Crypto.Kzg.FrPow.RISCV64.PublicCall left right := by
    constructor
    · rw [leftAt, rightAt, a.args.stack, b.args.stack, slots]
    · rw [leftAt, rightAt, a.args.output, b.args.output, slots]
    · rw [leftAt, rightAt, a.args.input, b.args.input, slots]
    · rw [leftAt, rightAt, a.args.exponentPtr, b.args.exponentPtr, slots]
    · rw [leftAt, rightAt, point_exponent a.args, point_exponent b.args]
    · rw [leftAt, rightAt, a.args.link, b.args.link]
  have trace := Crypto.Kzg.FrPow.RISCV64.serial_events_public same
  rw [leftAt, rightAt] at trace
  have pathB := b.path
  rw [← trace] at pathB
  exact ⟨_, a.path, pathB⟩

end Crypto.Kzg.RootsOfUnity.RISCV64
