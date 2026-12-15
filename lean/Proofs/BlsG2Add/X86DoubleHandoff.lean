import Proofs.BlsG2Add.X86DoubleCall

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

theorem enteredDouble_keeps (base : Val) (s : Cpu) (r : GPR) (live : s.ms = none)
    (stack : r ≠ .rsp) (first : r ≠ .rdi) (second : r ≠ .rsi) :
    (doubleEntered base s).regs.get r = s.regs.get r := by
  let d := step (address .rdi (.first 0)) s
  have made : d = _ := lea_reg s .rdi .rbx 0 3 live
  have src := lea_reg d .rsi .rsp 0 4 (by rw [made]; exact live)
  change ((step (address .rsi (.temporary 0)) d).regs.set .rsp
    ((step (address .rsi (.temporary 0)) d).regs.get .rsp-8#64)).get r = _
  rw [show step (address .rsi (.temporary 0)) d = _ from src,made,
    Regs.get_set_ne _ _ _ _ (Ne.symm stack),Regs.get_set_ne _ _ _ _ (Ne.symm second),
    Regs.get_set_ne _ _ _ _ (Ne.symm first)]

structure DoubleHandoff {base : Val} (c : Invocation base) (s out : Cpu) (events : List Event) : Prop where
  ready : AtWrapper c out 1260
  entered : DoubleArrival c (doubleEntered base s)
  child : ∃ (child : BlsG2Double.X86_64.Invocation (base+BitVec.ofInt 64 x86DoubleDelta)) (trace : List Event),
    child.cpu = doubleEntered base s ∧ BlsG2Double.X86_64.Transcript child out trace ∧
    events = (wrapperEvents doubleArguments s ++
      [((doubleReady s).rip,doubleCall,[⟨true,(doubleReady s).regs.get .rsp-8#64,8⟩])]) ++ trace
  value : DoubleDone c (doubleEntered base s) out
  xMask : out.regs.get .r14 = s.regs.get .r14
  yMask : out.regs.get .r15 = s.regs.get .r15

attribute [local irreducible] doubleEntered

theorem handoff_double {base : Val} (c : Invocation base) {s : Cpu} (before : AtWrapper c s 1248)
    (canonical : ∀ i, reduced (inputValue (layout c.cpu) (byteView s.mem) false i)) :
    ∃ out events, Path c.cpu c.authority s events out ∧ DoubleHandoff c s out events := by
  obtain ⟨entryEvents,entryRun,seen,arrival⟩ := enter_double c before canonical
  obtain ⟨out,trace,body,done,child,cpu,childRoute⟩ := run_double c arrival
  have preserved (r : GPR) (saved : ∃ i : Fin 6, savedReg i = r)
      (notSp : r ≠ .rsp) (notDst : r ≠ .rdi) (notSrc : r ≠ .rsi) :
      out.regs.get r = s.regs.get r := by
    obtain ⟨i,rfl⟩ := saved
    exact (done.saved i).trans (enteredDouble_keeps base s _ before.ready.live notSp notDst notSrc)
  have constFrame (p : Val) (away : ¬(stackRegion c.cpu).Contains p) :
      out.mem.read p = (doubleEntered base s).mem.read p := by
    apply done.frame p
    · exact fun hit => away (slice_inside _ _ _ c.stackValid (by change 1336 ≤ 2456; decide) (by decide) p hit)
    · have portion : pointRegion (layout c.cpu).work = slice (stackRegion c.cpu) 1344 288 := by
        change Region.mk (c.cpu.regs.get .rsp-1112#64) 288 = Region.mk (c.cpu.regs.get .rsp-2456#64+1344#64) 288
        apply congrArg (fun p => Region.mk p 288)
        bv_omega
      rw [portion]
      exact fun hit => away (slice_inside _ _ _ c.stackValid (by change 1632 ≤ 2456; decide) (by decide) p hit)
  have placed := arrival.placed.frame c (fun i p h => congrArg (fun x => some (none,x))
    (constFrame p (fun stack => c.stackCode i p ⟨stack,h⟩)))
  have pool := arrival.pool.frame c (fun op p h => congrArg (fun x => some (none,x))
    (constFrame p (fun stack => c.stackArithmetic op p ⟨stack,h⟩)))
  have pointers : Pointers (layout c.cpu) out := ⟨
    (preserved .rbx ⟨0,rfl⟩ (by decide) (by decide) (by decide)).trans before.ready.pointers.first,
    (preserved .rbp ⟨1,rfl⟩ (by decide) (by decide) (by decide)).trans before.ready.pointers.second,
    (preserved .r12 ⟨2,rfl⟩ (by decide) (by decide) (by decide)).trans before.ready.pointers.destination,
    done.stack⟩
  have head : Crypto.X86_64.Linked.LinkedReplay (family c.cpu.rip) c.authority s entryEvents (doubleEntered base s) := by
    rw [c.pc]
    exact entryRun
  have full := Path.localSegment head (Path.childSegment body (Path.nil out) :
    Path c.cpu c.authority (doubleEntered base s) (trace ++ []) out)
  refine ⟨out,entryEvents++trace,by simpa only [List.append_nil] using full,
    ⟨⟨⟨done.pc,pointers,placed,done.live⟩,pool⟩, arrival,⟨child,trace,cpu,childRoute,?_⟩,done,?_,?_⟩⟩
  · rw [seen]
  · exact preserved .r14 ⟨4,rfl⟩ (by decide) (by decide) (by decide)
  · exact preserved .r15 ⟨5,rfl⟩ (by decide) (by decide) (by decide)

end Crypto.BlsG2Add.X86_64
