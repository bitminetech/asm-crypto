import Proofs.KzgBlobToPoly.X86IterationEntry
import Proofs.KzgBlobToPoly.ReferencePrefix

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event MemoryEffect savedReg byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrFromBytes (parse)
open Crypto.Kzg.FrFromBytes.X86_64 (ownedStack linkageRegion outputRegion)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_subset)
open EthLib.Base.ByteOrder (toLE)
open AES128GHASH.RV64 (octets)

def outputAt {base : Val} (c : Invocation base) (i : Nat) :=
  valueArea (c.cpu.regs.get .rdi) c.n i

def inputAt {base : Val} (c : Invocation base) (i : Nat) :=
  valueArea (c.cpu.regs.get .rsi) c.n i

def childArea (s : Cpu) := regionSlice (stackArea s) 0 144

theorem digest_same {m n : Mem} {r : Region} (valid : r.Valid) (size : 32 ≤ r.bytes)
    (same : ∀ p, r.Contains p → m.read p = n.read p) : digestAt (byteView m) r.base = digestAt (byteView n) r.base := by
  have bytes : octets (byteView m) r.base 32 = octets (byteView n) r.base 32 := by
    unfold octets
    apply List.map_congr_left
    intro j inRange
    have hj := List.mem_range.mp inRange
    have member := caller_region_contains_offset r valid j (Nat.lt_of_lt_of_le hj size)
    simp only [byteView_read, same _ member]
  simp only [digestAt, bytes]

theorem Invocation.input_unwritable {base : Val} (c : Invocation base)
    (p : Val) (held : (inputArea c.cpu c.n).Contains p) : ¬c.authority.writable p := by
  intro writes
  rcases c.permissions.write p writes with stack | output
  · exact c.stackInput p ⟨stack, held⟩
  · exact c.outputInput p ⟨output, held⟩

structure Iteration {base : Val} (c : Invocation base) (s out : Cpu) (i : Nat) (events : List Event) : Prop where
  path : LinkedReplay (family base) c.authority s events out
  bound : events.length ≤ Crypto.Kzg.FrFromBytes.X86_64.stepBound + 7
  returned : out.rip = base + 50#64
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp
  saved : ∀ j : Fin 6, out.regs.get (savedReg j) = s.regs.get (savedReg j)
  status : out.regs.get .rax = Crypto.Kzg.FrFromBytes.status (digestAt (byteView s.mem) (inputAt c i).base)
  bytes : match parse (digestAt (byteView s.mem) (inputAt c i).base) with
    | some expected => toLE 32 (readLimbs out.mem (outputAt c i).base).value = expected
    | none => ∀ p, (outputAt c i).Contains p → out.mem.read p = s.mem.read p
  frame : ∀ p, ¬(childArea c.cpu).Contains p → ¬(outputAt c i).Contains p →
    out.mem.read p = s.mem.read p
  observation : ∃ h : Parser.Passing (parserBase base) (callState base s) c.authority,
    ∃ child, Parser.Trace (Parser.projected h) child ∧ events = preparationTrace s ++ child

attribute [local irreducible] callState

set_option maxRecDepth 18000 in
private theorem call_frame {base : Val} {c : Invocation base} {s : Cpu} {i : Nat}
    (reached : Prepared c s (callState base s) i) (p : Val) (away : ¬(childArea c.cpu).Contains p) :
    (callState base s).mem.read p = s.mem.read p := by
  have address : (c.cpu.regs.get .rsp - 64#64) = (regionSlice (stackArea c.cpu) 136 8).base := by
    have layout := (split_stack reached.point).2.2
    change (⟨(callState base s).regs.get .rsp, 8⟩ : Region) = _ at layout
    exact reached.point.stack.symm.trans (congrArg Region.base layout)
  rw [reached.memory, address]
  apply MemoryEffect.frame (.write .q _ _) s.mem p
  intro write
  obtain ⟨j, hj, rfl⟩ := write
  have valid := Crypto.HMACSHA256.regionSlice_valid (stackArea c.cpu) 136 8 c.stack_valid
    (by change 136 + 8 ≤ 200; decide)
  exact away (regionSlice_subset _ 136 8 0 144 c.stack_valid (by decide) (by decide)
    (by change 0 + 144 ≤ 200; decide) _ (caller_region_contains_offset _ valid _ hj))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
theorem iteration {base : Val} {c : Invocation base} {s : Cpu} {i : Nat}
    (point : Cursor c s i) (inside : i < c.n) (res : ParserResources c s) :
    ∃ out events, Iteration c s out i events := by
  have reached := prepare point inside res
  let h := parser_passing reached.point inside reached.resources
  obtain ⟨out, trace, child⟩ := Parser.execute h
  have prewrites := call_frame reached
  have inputEq : digestAt (byteView (callState base s).mem) ((callState base s).regs.get .rsi) =
      digestAt (byteView s.mem) (inputAt c i).base := by
    rw [reached.point.input]
    apply digest_same (value_valid c.inputValid inside) (by change 32 ≤ 32; decide)
    intro p hit
    exact reached.path.keeps_unwritable p (c.input_unwritable p (value_inside c.inputValid inside p hit))
  have dest : outputRegion (callState base s) = outputAt c i := by
    unfold outputRegion outputAt
    rw [reached.point.output]
    rfl
  have childOwned : ownedStack (callState base s) = regionSlice (stackArea c.cpu) 0 136 :=
    (split_stack reached.point).2.1
  have wordResult := child.result.value
  change (match parse (digestAt (byteView (callState base s).mem) ((callState base s).regs.get .rsi)) with
    | some bytes => toLE 32 (readLimbs out.mem (outputRegion (callState base s)).base).value = bytes
    | none => ∀ p, (outputRegion (callState base s)).Contains p → out.mem.read p = (callState base s).mem.read p) at wordResult
  rw [inputEq, dest] at wordResult
  have retStack : out.regs.get .rsp = s.regs.get .rsp := by
    have stack := child.result.stack
    change out.regs.get .rsp = (callState base s).regs.get .rsp + 8#64 at stack
    rw [stack, reached.point.stack, point.stack]
    have split : (64#64 : Val) = 56#64 + 8#64 := rfl
    rw [split, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  refine ⟨out, preparationTrace s ++ trace, reached.path.append child.path, ?_, ?_, child.result.live, retStack,
    ?_, ?_, ?_, ?_, ⟨h, trace, child.trace, rfl⟩⟩
  · have count : (preparationTrace s).length = 7 := by
      unfold preparationTrace argumentEvents
      simp only [List.length_append, List.length_cons, List.length_nil, wrapperEvents_length]
      decide +kernel
    rw [List.length_append, count]
    have limit := child.bounded
    omega
  · have pc := child.result.pc
    change out.rip = (callState base s).mem.readSize .q ((callState base s).regs.get .rsp) at pc
    exact pc.trans reached.point.link
  · intro j
    have member : ∀ k : Fin 6, savedReg k ∈ ([.rbx,.rbp,.r12,.r13,.r14,.r15] : List GPR) := by decide +kernel
    exact (child.result.saved j).trans (reached.reg _ (member j))
  · have code := child.result.status
    change out.regs.get .rax = Crypto.Kzg.FrFromBytes.status (digestAt (byteView (callState base s).mem)
      ((callState base s).regs.get .rsi)) at code
    rwa [inputEq] at code
  · cases good : parse (digestAt (byteView s.mem) (inputAt c i).base) with
    | some value => rw [good] at wordResult; exact wordResult
    | none =>
      rw [good] at wordResult
      intro p held
      refine (wordResult p held).trans (prewrites p ?_)
      intro inChild
      have stack := regionSlice_inside (stackArea c.cpu) 0 144 c.stack_valid
        (by change 0 + 144 ≤ 200; decide) p inChild
      exact c.stackOutput p ⟨stack, value_inside c.outputValid inside p held⟩
  · intro p awayStack awayOut
    have noStack : ¬(ownedStack (callState base s)).Contains p := by
      rw [childOwned]
      exact fun held => awayStack (regionSlice_subset _ 0 136 0 144 c.stack_valid (by decide)
        (by decide) (by change 0 + 144 ≤ 200; decide) _ held)
    have noDest : ¬(outputRegion (callState base s)).Contains p := dest.symm ▸ awayOut
    exact (child.frame p (fun hit => hit.elim noStack noDest)).trans (prewrites p awayStack)

end Crypto.Kzg.BlobToPoly.X86_64
