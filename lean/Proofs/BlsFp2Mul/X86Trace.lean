import Proofs.BlsFp2Mul.X86Complete
import Proofs.BlsG1Neg.X86CopyTrace

namespace Crypto.BlsFp2Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations observations_append ctrAccesses caller_enter_public caller_return_public)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state)
open Crypto.BlsFp2Neg.X86_64 (lea_reg move move_effect)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFp12Conjugate.X86_64 (src dst copyWord)

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  dst : s.regs.get .rdi = t.regs.get .rdi
  left : s.regs.get .rsi = t.regs.get .rsi
  right : s.regs.get .rdx = t.regs.get .rdx
  link : s.mem.readSize .q (linkRegion s).base = t.mem.readSize .q (linkRegion t).base

theorem SamePublic.layout {s t : Cpu} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsFp2Mul.X86_64.layout
  rw [same.sp, same.dst, same.left, same.right]

set_option maxRecDepth 14000 in
private theorem entry_public {s t : Cpu} (same : SamePublic s t) (ls : s.ms = none) (lt : t.ms = none) :
    observations savePointers s = observations savePointers t := by
  rw [savePointers, observations_append, observations_append, caller_enter_public 200#64 7 same.pc same.sp ls lt,
    caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt]
  have one := entered_caller_state s 200#64 7
  have two := entered_caller_state t 200#64 7
  have readyS := one.1.trans ls
  have readyT := two.1.trans lt
  have pc : (enteredCaller s 200#64 7).rip = (enteredCaller t 200#64 7).rip := by rw [one.2.1, two.2.1, same.pc]
  have moves (q : Cpu) (live : q.ms = none) :
      observations [Crypto.BlsFpMul.X86_64.mov .rbx .rdi, Crypto.BlsFpMul.X86_64.mov .rbp .rsi,
        Crypto.BlsFpMul.X86_64.mov .r12 .rdx] q =
      [(q.rip, Crypto.BlsFpMul.X86_64.mov .rbx .rdi, []),
       (q.rip + 3#64, Crypto.BlsFpMul.X86_64.mov .rbp .rsi, []),
       (q.rip + 6#64, Crypto.BlsFpMul.X86_64.mov .r12 .rdx, [])] := by
    change observations [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx] q = _
    simp only [observations]
    rw [move_effect _ .rbx .rdi live, move_effect _ .rbp .rsi (by exact live)]
    simp only [BitVec.add_assoc]
    rfl
  rw [moves _ readyS, moves _ readyT, pc]

private theorem args_public (site : CallSite) {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    observations (operationArgs site) s = observations (operationArgs site) t := by
  cases site <;> simp (config := {decide := true}) [operationArgs, firstMulArgs, secondMulArgs, leftAddArgs,
    rightAddArgs, crossMulArgs, crossSub0Args, crossSub1Args, realSubArgs, address,
    observations, ctrAccesses, lea_reg, ls, lt, pc, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

private theorem leaf_public (op : Operation) {s t a b : Cpu} {authA authB : Authority} {e f : List Event}
    (same : SamePublic s t) (pcA : a.rip = (operationImage op).address s)
    (pcB : b.rip = (operationImage op).address t)
    (addresses : Crypto.BlsFpMul.X86_64.PublicPointers a b)
    (x : LeafObservation op s authA a e) (y : LeafObservation op t authB b f) : e = f := by
  have target : (operationImage op).address s = (operationImage op).address t := by
    cases op <;> simp only [operationImage, Image.address, x86Callee, same.pc]
  have pc := pcA.trans (target.trans pcB.symm)
  cases op
  · obtain ⟨inA, ea⟩ := x
    obtain ⟨inB, eb⟩ := y
    have pos : Image.montgomery.address s = Image.montgomery.address t := target
    rw [← pos] at inB
    rw [ea, eb]
    exact Crypto.BlsFpMul.X86_64.public_trace inA inB addresses
  · have pos : Image.addition.address s = Image.addition.address t := target
    unfold LeafObservation at x y
    rw [← pos] at y
    exact Crypto.BlsFpAdd.X86_64.public_trace x y
      ⟨pc, fun _ => ⟨addresses.left, addresses.right⟩, addresses.result, addresses.stack⟩ pcA
  · have pos : Image.subtract.address s = Image.subtract.address t := target
    unfold LeafObservation at x y
    rw [← pos] at y
    exact Crypto.BlsFpSub.X86_64.public_trace x y
      ⟨pc, fun _ => ⟨addresses.left, addresses.right⟩, addresses.result, addresses.stack⟩ pcA

set_option maxRecDepth 17000 in
set_option maxHeartbeats 7000000 in
private theorem site_public (site : CallSite) {s t a b : Cpu} {authA authB : Authority} {e f : List Event}
    (same : SamePublic s t) (pa : Pointers s a) (pb : Pointers t b)
    (pcA : a.rip = s.rip + BitVec.ofNat 64 (CallSite.prepareOffset site))
    (pcB : b.rip = t.rip + BitVec.ofNat 64 (CallSite.prepareOffset site))
    (la : a.ms = none) (lb : b.ms = none)
    (el : SiteObservation site s a authA e) (er : SiteObservation site t b authB f) : e = f := by
  have ca := prepare_call site s a la
  have cb := prepare_call site t b lb
  have callerSP : a.regs.get .rsp = b.regs.get .rsp := by rw [pa.work, pb.work, same.layout]
  have callerPC : a.rip = b.rip := by rw [pcA, pcB, same.pc]
  have addr (p : Address) : resolved a p = resolved b p := by rw [pa.resolve, pb.resolve, same.layout]
  have pointers : Crypto.BlsFpMul.X86_64.PublicPointers (actualEntry site s a) (actualEntry site t b) := by
    refine ⟨?_, ca.destination.trans ((addr _).trans cb.destination.symm),
      ca.left.trans ((addr _).trans cb.left.symm), ca.right.trans ((addr _).trans cb.right.symm)⟩
    rw [ca.stack, cb.stack, callerSP]
  have argPC : (actualArgs site a).rip = (actualArgs site b).rip := by
    rw [args_pc site s a la pcA, args_pc site t b lb pcB, same.pc]
  have argSP : (actualArgs site a).regs.get .rsp = (actualArgs site b).regs.get .rsp := by
    unfold actualArgs
    rw [(arguments_ready site a la).stack, (arguments_ready site b lb).stack, callerSP]
  have call : callEvent site (actualArgs site a) = callEvent site (actualArgs site b) := by
    simp only [callEvent, argPC, argSP]
  obtain ⟨x, one, rfl⟩ := el
  obtain ⟨y, two, rfl⟩ := er
  have leaf := leaf_public site.operation same ca.callee cb.callee pointers one two
  simp only [siteHead, args_public site callerPC la lb, call, leaf]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9500000 in
private theorem body_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {n : Nat} {e f : List Event} (left : BodyObservation a.cpu a.authority n e)
    (right : BodyObservation b.cpu b.authority n f) : e = f := by
  induction left generalizing f with
  | entry =>
    cases right
    exact entry_public same a.live b.live
  | @site n fit past next lhs stepA ih =>
    cases right with
    | @site _ _ old tail rhs stepB =>
      obtain ⟨_, _, fa, _⟩ := body_run a n (by omega)
      obtain ⟨_, _, fb, _⟩ := body_run b n (by omega)
      let site := siteAt ⟨n, fit⟩
      have atA : (bodyState a.cpu n).rip = a.cpu.rip + BitVec.ofNat 64 (CallSite.prepareOffset site) := by
        rw [fa.pc, (body_pc a.cpu ⟨n, fit⟩).1]
      have atB : (bodyState b.cpu n).rip = b.cpu.rip + BitVec.ofNat 64 (CallSite.prepareOffset site) := by
        rw [fb.pc, (body_pc b.cpu ⟨n, fit⟩).1]
      exact congrArg₂ List.append (ih rhs)
        (site_public site same fa.pointers fb.pointers atA atB fa.live fb.live stepA stepB)

private theorem copy_setup_public {a b : Cpu} (pc : a.rip = b.rip) (la : a.ms = none) (lb : b.ms = none) :
    observations setupCopy a = observations setupCopy b := by
  simp (config := {decide := true}) [setupCopy, address, observations, ctrAccesses, lea_reg, la, lb, pc,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

theorem copy_observations {s : Cpu} {ops : List Instr} (shape : ops.all wrapperShape = true) :
    observations ops s = Crypto.BlsG1Neg.X86_64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at shape
    have access : ctrAccesses s i = Crypto.BlsFpNeg.X86_64.localAccesses s i := by
      rcases i with ⟨op, len⟩
      cases op <;> simp [wrapperShape] at shape
      all_goals rfl
    rw [observations, Crypto.BlsG1Neg.X86_64.observations, access, ih shape.2]

private theorem copy_shape : ((List.replicate 6 copyWord).flatten).all wrapperShape = true := by decide +kernel

private theorem exit_public {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    exitEvents a.cpu = exitEvents b.cpu := by
  obtain ⟨_, pa, fa, _⟩ := body_run a 8 (by decide)
  obtain ⟨_, pb, fb, _⟩ := body_run b 8 (by decide)
  have pc : (bodyState a.cpu 8).rip = (bodyState b.cpu 8).rip := by rw [fa.pc, fb.pc, same.pc]
  have la := copy_ready fa.pointers fa.live
  have lb := copy_ready fb.pointers fb.live
  have hi : (atCopy (bodyState a.cpu 8)).rip = (atCopy (bodyState b.cpu 8)).rip := by
    unfold atCopy
    rw [(copy_layout _ fa.live).2.2.1, (copy_layout _ fb.live).2.2.1, pc]
  have copy : observations outputCopy (bodyState a.cpu 8) = observations outputCopy (bodyState b.cpu 8) := by
    rw [exact_copy, observations_append, observations_append, copy_setup_public pc fa.live fb.live,
      copy_observations copy_shape, copy_observations copy_shape]
    have code : (List.replicate 6 copyWord).flatten = Crypto.BlsG1Neg.X86_64.copySequence 6 := by decide +kernel
    rw [code, Crypto.BlsG1Neg.X86_64.copy_sequence_events 6 (execute setupCopy (bodyState a.cpu 8)) la.live,
      Crypto.BlsG1Neg.X86_64.copy_sequence_events 6 (execute setupCopy (bodyState b.cpu 8)) lb.live]
    rw [show (execute setupCopy (bodyState a.cpu 8)).regs.get .rcx = _ from la.source,
      show (execute setupCopy (bodyState b.cpu 8)).regs.get .rcx = _ from lb.source,
      show (execute setupCopy (bodyState a.cpu 8)).regs.get .rdx = _ from la.target,
      show (execute setupCopy (bodyState b.cpu 8)).regs.get .rdx = _ from lb.target,
      show (execute setupCopy (bodyState a.cpu 8)).rip = _ from hi, same.layout]
    rfl
  have xa := (copy_result a fa.pointers fa.pc fa.live (pa.keeps_placed a.placed)).2
  have xb := (copy_result b fb.pointers fb.pc fb.live (pb.keeps_placed b.placed)).2
  have exitPC : (copiedState a.cpu).rip = (copiedState b.cpu).rip := xa.pc.trans (congrArg (· + 274#64) same.pc |>.trans xb.pc.symm)
  have exitSP : (copiedState a.cpu).regs.get .rsp = (copiedState b.cpu).regs.get .rsp :=
    xa.stack.trans (congrArg Layout.work same.layout |>.trans xb.stack.symm)
  simp only [exitEvents, copy, caller_return_public 200#64 7 exitPC exitSP xa.live xb.live]

theorem public_trace {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {e f : List Event} (left : CallObservation a.cpu a.authority e) (right : CallObservation b.cpu b.authority f) :
    e = f := by
  obtain ⟨ea, obA, rfl⟩ := left
  obtain ⟨eb, obB, rfl⟩ := right
  rw [body_public a b same obA obB, exit_public a b same]

end Crypto.BlsFp2Mul.X86_64
