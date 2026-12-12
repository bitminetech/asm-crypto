import Proofs.KzgBlobToPoly.RISCVResources
import Proofs.KzgBlobToPoly.RISCVParserEffect

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.FrFromBytes (parse)
open Crypto.Kzg.FrFromBytes.RISCV64 (encode outputRegion stackRegion stepBound)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.FrFromDigest.RISCV64 (savedReg)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (observations)
open AES128GHASH.RV64 (octets)

def outputAt {base : Addr} (c : Invocation base) (i : Nat) :=
  valueArea (c.cpu.reg 12#5) c.n i

def inputAt {base : Addr} (c : Invocation base) (i : Nat) :=
  valueArea (c.cpu.reg 10#5) c.n i

def childArea (s : CPU) := regionSlice (stackArea s) 0 224

theorem child_inside {base : Addr} (c : Invocation base) (p : Addr) (held : (childArea c.cpu).Contains p) :
    (stackArea c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stack_valid (by change 0 + 224 ≤ 336; decide) p held

structure Iteration {base : Addr} (c : Invocation base) (s out : CPU) (i : Nat)
    (events : List (List Access)) : Prop where
  path : Path base s events out
  bounded : events.length ≤ stepBound + 5
  returned : out.pc = base + 54#64
  stack : out.reg 2#5 = s.reg 2#5
  output : out.reg 19#5 = s.reg 19#5
  input : out.reg 18#5 = s.reg 18#5
  count : out.reg 9#5 = s.reg 9#5
  index : out.reg 20#5 = s.reg 20#5
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = s.reg r
  status : out.reg 10#5 = Crypto.Kzg.FrFromBytes.status (digestAt s.mem (inputAt c i).base)
  bytes : match parse (digestAt s.mem (inputAt c i).base) with
    | some expected => encode (readLimbs out.mem (outputAt c i).base) = expected
    | none => ∀ p, (outputAt c i).Contains p → out.mem.cells p = s.mem.cells p
  frame : ∀ p, ¬(childArea c.cpu).Contains p → ¬(outputAt c i).Contains p →
    out.mem.cells p = s.mem.cells p
  observation : ∃ h : Parser.Passing (parserBase base) (preCall s),
    ∃ child, Parser.Trace (Parser.projected h) child ∧ events = prepareTrace s ++ child

theorem Iteration.keeps_saved {base : Addr} {c : Invocation base} {s out : CPU}
    {i : Nat} {events : List (List Access)} (run : Iteration c s out i events)
    (index : i < c.n) (p : Addr) (held : (savedArea c.cpu).Contains p) :
    out.mem.cells p = s.mem.cells p := by
  apply run.frame p
  · intro inside
    exact regionSlices_disjoint _ 0 224 224 112 c.stack_valid (by decide)
      (by change 224 + 112 ≤ 336; decide) p ⟨inside, (saved_slice c.cpu).symm ▸ held⟩
  · exact fun hit => c.stackOutput p ⟨saved_inside c p held, value_inside c.outputValid index p hit⟩

theorem Iteration.keeps_shared {base : Addr} {c : Invocation base} {s out : CPU}
    {i : Nat} {events : List (List Access)} (run : Iteration c s out i events)
    (index : i < c.n) (p : Addr) (held : (scope base c.cpu c.n).shared p) :
    out.mem.cells p = s.mem.cells p := by
  apply run.frame p
  · exact fun stack => c.separated p held (.inl (child_inside c p stack))
  · exact fun output => c.separated p held (.inr (value_inside c.outputValid index p output))

theorem Iteration.keeps_input {base : Addr} {c : Invocation base} {s out : CPU}
    {i : Nat} {events : List (List Access)} (run : Iteration c s out i events)
    (index : i < c.n) (p : Addr) (held : (inputArea c.cpu c.n).Contains p) :
    out.mem.cells p = s.mem.cells p :=
  run.keeps_shared index p (.inr (.inr (.inr (.inl held))))

theorem Iteration.resources {base : Addr} {c : Invocation base} {s out : CPU}
    {i : Nat} {events : List (List Access)} (run : Iteration c s out i events)
    (index : i < c.n) (res : ParserResources c s) : ParserResources c out :=
  res.advance run.path (fun p hit => run.keeps_shared index p (.inr (.inl hit)))
    (fun p hit => run.keeps_shared index p (.inr (.inr (.inl hit))))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3500000 in
theorem iteration {base : Addr} {c : Invocation base} {s : CPU} {i : Nat}
    (point : Cursor c s i) (index : i < c.n) (res : ParserResources c s) :
    ∃ out events, Iteration c s out i events := by
  have initial := prepare point index res
  let invocation := parser_passing initial.point index (res.same_memory initial.memory)
  obtain ⟨out, child, executed⟩ := Parser.execute invocation
  have effect := executed.effect
  have dest : outputRegion (preCall s) = outputAt c i := by
    unfold outputRegion outputAt
    rw [initial.point.output]
    rfl
  have stack : stackRegion (preCall s) = childArea c.cpu := by
    change (⟨(preCall s).reg 2#5 - 224#64, 224⟩ : Region) = ⟨c.cpu.reg 2#5 - 336#64 + 0#64, 224⟩
    rw [initial.point.stack, BitVec.sub_sub, BitVec.add_zero]
    rfl
  have value := effect.bytes
  rw [initial.memory, initial.point.input, dest] at value
  have code := effect.status
  rw [initial.memory, initial.point.input] at code
  have keep (idx : Fin 13) (r : Reg) (eq : savedReg idx = r)
      (relevant : r ∈ ([9#5, 18#5, 19#5, 20#5, 3#5, 4#5] : List Reg)) :
      out.reg r = s.reg r := by
    have same := effect.saved idx
    rw [eq] at same
    exact same.trans (initial.cursor r relevant)
  refine ⟨out, prepareTrace s ++ child, initial.ran.append executed.path, ?_,
    effect.returned.trans initial.point.link, effect.sp.trans (initial.point.stack.trans point.stack.symm),
    keep 4 _ (by decide) (by decide), keep 3 _ (by decide) (by decide),
    keep 2 _ (by decide) (by decide), keep 5 _ (by decide) (by decide),
    fun r watched => (effect.fixed r watched).trans (initial.cursor r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at watched ⊢
      tauto)), code, value, ?_, ⟨invocation, child, executed.trace, rfl⟩⟩
  · have lengths (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
        (observations ops s).length = ops.length := by
      induction ops generalizing s with
      | nil => rfl
      | cons first rest ih => simp only [observations, List.length_cons, ih]
    have count : (prepareTrace s).length = 5 := by
      simp only [prepareTrace, List.length_append, lengths]
      decide +kernel
    rw [List.length_append, count]
    have limit := executed.bounded
    omega
  · intro p awayStack awayOut
    have preserved := effect.frame p (fun hit => awayStack (stack ▸ hit)) (fun hit => awayOut (dest ▸ hit))
    exact preserved.trans (congrArg (fun m : Arm64.Memory => m.cells p) initial.memory)

end Crypto.Kzg.BlobToPoly.RISCV64
