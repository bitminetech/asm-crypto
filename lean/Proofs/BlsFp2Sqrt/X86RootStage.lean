import Proofs.BlsFp2Sqrt.X86Guard

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul (fromFp)
open ARM64 (written_coefficients written_frame selectedValue sourceArea destinationArea)

def resultValues (m : Mem) (addr : Val) : Nat × Nat := (readFp2 (byteView m) addr).values

structure BeforeExit {base : Val} (c : Invocation base) (s out : Cpu) : Prop where
  pc : out.rip = if accepted c.cpu then base+688#64 else base+692#64
  live : out.ms = none
  ctx : Context c out
  stack : out.regs.get .rsp = (workArea c.cpu).base
  frame : ∀ p, ¬(outputArea c.cpu).Contains p → out.mem.read p = s.mem.read p
  failure : accepted c.cpu = false → out.mem = s.mem
  result : ∀ value, reference (inputValue c.cpu) = some value →
    resultValues out.mem (outputArea c.cpu).base = value

private theorem test_pointer {base : Val} {c : Invocation base} {s : Cpu} {r : GPR}
    (live : s.ms = none) (p : Pointers c s) : Pointers c (step (testResult r) s) := by
  rw [test_result s r live]
  exact ⟨p.work,p.input,p.output,p.exponent⟩

private theorem guard_pointer {base : Val} {c : Invocation base} {s t : Cpu}
    (a : RootComputed c s) (g : Guarded c s t) : Pointers c t := by
  constructor
  · rw [g.regs]; exact a.pointers.work
  · rw [g.regs]; exact a.pointers.input
  · rw [g.regs]; exact a.pointers.output
  · rw [g.regs]; exact a.pointers.exponent

private theorem work_pair {base : Val} {c : Invocation base} {s : Cpu} (q : Pointers c s) :
    s.regs.get .rsp+96#64 = (slot c.cpu 2).base ∧ s.regs.get .rsp+96#64+48#64 = (slot c.cpu 3).base := by
  rw [q.work]
  constructor <;> unfold workArea slot Crypto.HMACSHA256.regionSlice <;> simp only [BitVec.add_assoc] <;> rfl

private theorem result_view (m : Mem) (p : Val) :
    (readFp2 (withRootPermissions (byteView m)) p).values = resultValues m p := rfl

private theorem projected_cell {m n : Mem} (p : Val)
    (same : (withRootPermissions (byteView m)).cells p = (withRootPermissions (byteView n)).cells p) :
    m.read p = n.read p :=
  congrArg (fun o : Option (Option Arm64.Perm × BitVec 8) => (o.map Prod.snd).getD 0#8) same

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8500000 in
theorem store_success {base : Val} {c : Invocation base} {s t : Cpu} (before : RootComputed c s)
    (guard : Guarded c s t) (yes : accepted c.cpu = true) :
    ∃ trace out, LinkedReplay (family base) c.authority t trace out ∧ BeforeExit c s out ∧
      trace = setupTrace (base+488#64) [testResult .r13] ++
        rootTrace (base+491#64) (workArea c.cpu).base (outputArea c.cpu).base 6 := by
  let u := step (testResult .r13) t
  let out := execute (rootPrefix 6) u
  have atTest : t.rip = base+488#64 := guard.pc.trans (if_pos yes)
  have tests := test_result t .r13 guard.live
  have test := plain_run guard.ctx flag_code.2.2.2 (fun i h => List.mem_singleton.mp h ▸ plain_test .r13)
    (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel) (show t.rip = base+BitVec.ofNat 64 488 from atTest) guard.live
  change LinkedReplay (family base) c.authority t (setupTrace t.rip [testResult .r13]) u at test
  have context := guard.ctx.advance test
  have pc : u.rip = base+491#64 := by
    rw [show u.rip = t.rip+3#64 from congrArg Cpu.rip tests,atTest,BitVec.add_assoc]; rfl
  have live : u.ms = none := (congrArg Cpu.ms tests).trans guard.live
  have mem : u.mem = s.mem := (congrArg Cpu.mem tests).trans guard.mem
  have ptr := test_pointer (r := .r13) guard.live (guard_pointer before guard)
  have tag : u.flags.zf = swapRoot c.cpu := by
    have same : t.regs.get .r13 = s.regs.get .r13 := by rw [guard.regs]
    rw [show u.flags.zf = _ from test_flag t .r13 guard.live,same,before.swap]
    cases swapRoot c.cpu <;> decide
  obtain ⟨rights,grants⟩ := root_rights_at ptr yes
  have packet := root_packet pc live rights grants 6 (by decide)
  have write : LinkedReplay (family base) c.authority u _ out :=
    wrapper_run c root_image (loaded_wrapper_view (context.loaded .wrapper)) packet
  have computed : RootMany u out 6 := root_many live rights 6 (by decide)
  have swapped : (outputView u).pstate.z = swapRoot c.cpu := (output_view_swap _).trans tag
  have source := output_view_src u
  have target : (destinationArea (outputView u)).base = (outputArea c.cpu).base :=
    (output_view_dst u).trans ptr.output
  have starts := work_pair ptr
  have words := written_coefficients rights
  rw [target] at words
  have result : resultValues out.mem (outputArea c.cpu).base =
      (if swapRoot c.cpu then (fromFp (imaginary c.cpu), fromFp (candidate c.cpu))
        else (fromFp (candidate c.cpu),fromFp (imaginary c.cpu))) := by
    have low : (readWords (outputView u).mem ((sourceArea (outputView u)).base)).value =
        fromFp (candidate c.cpu) := by
      rw [source,starts.1,output_view_mem]
      change (readWords (byteView u.mem) (slot c.cpu 2).base).value = _
      rw [mem]
      exact (congrArg Crypto.BlsFpNeg.Words.value (Crypto.BlsFp2Square.X86_64.words_view s _)).symm.trans before.real
    have high : (readWords (outputView u).mem ((sourceArea (outputView u)).base+48#64)).value =
        fromFp (imaginary c.cpu) := by
      rw [source,starts.2,output_view_mem]
      change (readWords (byteView u.mem) (slot c.cpu 3).base).value = _
      rw [mem]
      exact (congrArg Crypto.BlsFpNeg.Words.value (Crypto.BlsFp2Square.X86_64.words_view s _)).symm.trans before.imag
    rw [← result_view]
    rw [computed.memory,words]
    unfold BlsFp2Add.Coefficients.values selectedValue
    rw [swapped]
    cases swapRoot c.cpu <;> simp only [Bool.false_beq,Bool.true_beq,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,if_true,if_false,BitVec.add_zero] <;> rw [low,high]
  have frame (p : Val) (outside : ¬(outputArea c.cpu).Contains p) : out.mem.read p = s.mem.read p := by
    have atDestination : destinationArea (outputView u) = outputArea c.cpu := by
      have t := target
      change (outputView u).readReg64 .x14 = _ at t
      rw [destinationArea,t]; rfl
    have cell := written_frame rights 6 (by decide) p (atDestination.symm ▸ outside)
    rw [← computed.memory] at cell
    exact (projected_cell p cell).trans (congrArg (fun m : Mem => m.read p) mem)
  have last : out.rip = if accepted c.cpu then base+688#64 else base+692#64 := by
    rw [computed.pc,pc,if_pos yes,BitVec.add_assoc]; rfl
  refine ⟨_,out,test.append write,⟨last,computed.live,context.advance write,
    (computed.other .rsp (by decide) (by decide) (by decide)).trans ptr.work,frame,?_,?_⟩,?_⟩
  · intro no; rw [yes] at no; cases no
  · intro value eq
    have acceptedTag : normTag c.cpu = 1#64 := by
      have h := yes
      rw [accepted_tag] at h
      exact beq_iff_eq.mp h
    rw [ref_value,if_pos acceptedTag] at eq
    exact result.trans (Option.some.inj eq)
  · rw [atTest,pc,ptr.work,ptr.output]

private theorem store_reject {base : Val} {c : Invocation base} {s t : Cpu}
    (before : RootComputed c s) (guard : Guarded c s t) (no : accepted c.cpu = false) :
    BeforeExit c s t := by
  refine ⟨by simpa [no] using guard.pc,guard.live,guard.ctx,(guard_pointer before guard).work,
    fun p _ => congrArg (fun m : Mem => m.read p) guard.mem,fun _ => guard.mem,?_⟩
  intro value eq
  rw [accepted,eq] at no
  cases no

private theorem root_trace_length (pc sp dst : Val) (n : Nat) :
    (rootTrace pc sp dst n).length = 7*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rootTrace,rootEvents,ih,Nat.mul_succ]

theorem output_pair {base : Val} {c d : Invocation base} (pub : SamePublic c d) {s t : Cpu}
    (a : RootComputed c s) (b : RootComputed d t) :
    ∃ x y trace, trace.length ≤ 45 ∧ LinkedReplay (family base) c.authority s trace x ∧
      LinkedReplay (family base) d.authority t trace y ∧ BeforeExit c s x ∧ BeforeExit d t y := by
  obtain ⟨ga,guardA⟩ := guard_stage a
  obtain ⟨gb,guardB⟩ := guard_stage b
  cases status : accepted c.cpu
  · have no : accepted d.cpu = false := pub.status.symm.trans status
    exact ⟨_,_,_,by change 2 ≤ 45; decide,ga,gb,store_reject a guardA status,store_reject b guardB no⟩
  · have yes : accepted d.cpu = true := pub.status.symm.trans status
    obtain ⟨ea,x,xa,rx,seqA⟩ := store_success a guardA status
    obtain ⟨eb,y,yb,ry,seqB⟩ := store_success b guardB yes
    have stack : (workArea c.cpu).base = (workArea d.cpu).base := by rw [work_address,work_address,pub.stack]
    rw [seqB,← stack,← pub.output,← seqA] at yb
    refine ⟨x,y,_,?_,ga.append xa,gb.append yb,rx,ry⟩
    rw [List.length_append,seqA,List.length_append,root_trace_length]
    change 2+(1+7*6) ≤ 45
    decide

end Crypto.BlsFp2Sqrt.X86_64
