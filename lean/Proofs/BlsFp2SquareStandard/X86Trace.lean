import Proofs.BlsFp2SquareStandard.X86Complete

namespace Crypto.BlsFp2SquareStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations observations_append ctrAccesses caller_enter_public caller_return_public)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state)
open Crypto.BlsFp2Neg.X86_64 (lea_reg move move_effect)
open Crypto.HMACSHA256.X86_64 (returnCode)

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  dst : s.regs.get .rsi = t.regs.get .rsi
  input : s.regs.get .rdi = t.regs.get .rdi
  link : s.mem.readSize .q (linkRegion s).base = t.mem.readSize .q (linkRegion t).base

theorem SamePublic.layout {s t : Cpu} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsFp2SquareStandard.X86_64.layout stackRegion
  rw [same.sp, same.dst, same.input]

private theorem moves (q : Cpu) (live : q.ms = none) :
    observations [Crypto.BlsFpMul.X86_64.mov .rbx .rsi, Crypto.BlsFpMul.X86_64.mov .rbp .rdi] q =
      [(q.rip, Crypto.BlsFpMul.X86_64.mov .rbx .rsi, []),
       (q.rip + 3#64, Crypto.BlsFpMul.X86_64.mov .rbp .rdi, [])] := by
  change observations [move .rbx .rsi, move .rbp .rdi] q = _
  simp only [observations]
  rw [move_effect _ .rbx .rsi live]
  rfl

set_option maxRecDepth 14000 in
private theorem entry_public {s t : Cpu} (same : SamePublic s t) (ls : s.ms = none) (lt : t.ms = none) :
    observations capture s = observations capture t := by
  rw [capture, observations_append, observations_append, caller_enter_public 200#64 7 same.pc same.sp ls lt,
    caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt]
  have one := entered_caller_state s 200#64 7
  have two := entered_caller_state t 200#64 7
  have readyS := one.1.trans ls
  have readyT := two.1.trans lt
  have pc : (enteredCaller s 200#64 7).rip = (enteredCaller t 200#64 7).rip := by rw [one.2.1, two.2.1, same.pc]
  rw [moves _ readyS, moves _ readyT, pc]

private theorem args_public (site : Site) {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    observations (arguments site) s = observations (arguments site) t := by
  cases site <;> simp (config := {decide := true}) [arguments, address, observations, ctrAccesses, lea_reg, ls, lt, pc,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
private theorem leaf_public {sha : Bool} (op : Operation) {s t a b : Cpu}
    {authA authB : Authority} {e f : List Event}
    (same : SamePublic s t) (pcA : a.rip = imageAddress sha s.rip (operationImage sha op))
    (pcB : b.rip = imageAddress sha t.rip (operationImage sha op))
    (liveA : a.ms = none) (liveB : b.ms = none)
    (addresses : Crypto.BlsFpMul.X86_64.StandardCall.PublicPointers a b)
    (x : LeafObservation sha op s authA a e) (y : LeafObservation sha op t authB b f) : e = f := by
  have target : imageAddress sha s.rip (operationImage sha op) =
      imageAddress sha t.rip (operationImage sha op) := by rw [same.pc]
  have pc := pcA.trans (target.trans pcB.symm)
  cases op
  · change imageAddress sha s.rip .add = imageAddress sha t.rip .add at target
    unfold LeafObservation at x y
    rw [← target] at y
    exact Crypto.BlsFpAdd.X86_64.Standard.entry_public x y liveA liveB
      ⟨pc, addresses.left, addresses.right, addresses.result, addresses.stack⟩ pcA
  · change imageAddress sha s.rip .sub = imageAddress sha t.rip .sub at target
    unfold LeafObservation at x y
    rw [← target] at y
    exact Crypto.BlsFpSub.X86_64.Standard.entry_public x y liveA liveB
      ⟨pc, addresses.left, addresses.right, addresses.result, addresses.stack⟩ pcA
  · cases sha
    · change imageAddress false s.rip .mul = imageAddress false t.rip .mul at target
      obtain ⟨inA, ea⟩ := x
      obtain ⟨inB, eb⟩ := y
      rw [← target] at inB
      rw [ea, eb]
      exact Crypto.BlsFpMul.X86_64.StandardCall.public_trace inA inB addresses
    · change imageAddress true s.rip .adx = imageAddress true t.rip .adx at target
      obtain ⟨inA, ea⟩ := x
      obtain ⟨inB, eb⟩ := y
      rw [← target] at inB
      rw [ea, eb]
      exact Crypto.BlsFpMul.X86_64.ADX.public_trace inA inB
        ⟨addresses.stack, addresses.result, addresses.left, addresses.right⟩

set_option maxRecDepth 17000 in
set_option maxHeartbeats 7000000 in
private theorem site_public {sha : Bool} (site : Site) {s t a b : Cpu} {authA authB : Authority} {e f : List Event}
    (same : SamePublic s t) (pa : Pointers s a) (pb : Pointers t b)
    (pcA : a.rip = s.rip + BitVec.ofNat 64 (prepareOffset site))
    (pcB : b.rip = t.rip + BitVec.ofNat 64 (prepareOffset site))
    (la : a.ms = none) (lb : b.ms = none)
    (el : SiteObservation sha site s a authA e) (er : SiteObservation sha site t b authB f) : e = f := by
  have ca := prepare_call sha site s a la
  have cb := prepare_call sha site t b lb
  have callerSP : a.regs.get .rsp = b.regs.get .rsp := by rw [pa.scratch, pb.scratch, same.layout]
  have callerPC : a.rip = b.rip := by rw [pcA, pcB, same.pc]
  have addr (p : Slot) : resolve a p = resolve b p := by rw [pa.resolve, pb.resolve, same.layout]
  have pointers : Crypto.BlsFpMul.X86_64.StandardCall.PublicPointers (actualEntry site s a) (actualEntry site t b) := by
    refine ⟨?_, ca.destination.trans ((addr _).trans cb.destination.symm),
      ca.left.trans ((addr _).trans cb.left.symm), ca.right.trans ((addr _).trans cb.right.symm)⟩
    rw [ca.stack, cb.stack, callerSP]
  have argPC : (actualArgs site a).rip = (actualArgs site b).rip := by
    rw [args_pc site s a la pcA, args_pc site t b lb pcB, same.pc]
  have argSP : (actualArgs site a).regs.get .rsp = (actualArgs site b).regs.get .rsp := by
    rw [(prepare site a la).sp, (prepare site b lb).sp, callerSP]
  have call : callEvent site (actualArgs site a) = callEvent site (actualArgs site b) := by
    simp only [callEvent, argPC, argSP]
  obtain ⟨x, one, rfl⟩ := el
  obtain ⟨y, two, rfl⟩ := er
  have leaf := leaf_public site.op same ca.callee cb.callee ca.live cb.live pointers one two
  simp only [siteHead, args_public site callerPC la lb, call, leaf]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7500000 in
theorem public_trace {sha : Bool} {base : Val} (a b : Invocation sha base) (same : SamePublic a.cpu b.cpu)
    {e f : List Event} (one : CallObservation sha a.cpu a.authority e) (two : CallObservation sha b.cpu b.authority f) :
    e = f := by
  obtain ⟨ea, bodyA, rfl⟩ := one
  obtain ⟨eb, bodyB, rfl⟩ := two
  obtain ⟨sA, dA, cA, rA, iA, sumA, diffA, crossA, realA, imagA, rfl⟩ := bodyA.proof
  obtain ⟨sB, dB, cB, rB, iB, sumB, diffB, crossB, realB, imagB, rfl⟩ := bodyB.proof
  obtain ⟨_, _, ⟨ra⟩, _⟩ := run_body a
  obtain ⟨_, _, ⟨rb⟩, _⟩ := run_body b
  have sum := site_public .sum same (pointers_captured _ a.live) (pointers_captured _ b.live)
    (capture_pc _ a.live) (capture_pc _ b.live) (capture_live _ a.live) (capture_live _ b.live) sumA sumB
  have diff := site_public .difference same ra.sum.pointers rb.sum.pointers ra.sum.pc rb.sum.pc ra.sum.live rb.sum.live diffA diffB
  have cross := site_public .cross same ra.difference.pointers rb.difference.pointers ra.difference.pc rb.difference.pc
    ra.difference.live rb.difference.live crossA crossB
  have real := site_public .real same ra.cross.pointers rb.cross.pointers ra.cross.pc rb.cross.pc ra.cross.live rb.cross.live realA realB
  have imag := site_public .imaginary same ra.real.pointers rb.real.pointers ra.real.pc rb.real.pc ra.real.live rb.real.live imagA imagB
  have pc : (afterBody sha a.cpu).rip = (afterBody sha b.cpu).rip := by rw [ra.imaginary.pc, rb.imaginary.pc, x86Resume, x86Resume, same.pc]
  have sp : (afterBody sha a.cpu).regs.get .rsp = (afterBody sha b.cpu).regs.get .rsp := by
    rw [ra.imaginary.pointers.scratch, rb.imaginary.pointers.scratch, same.layout]
  rw [entry_public same a.live b.live, sum, diff, cross, real, imag,
    caller_return_public 200#64 7 pc sp ra.imaginary.live rb.imaginary.live]

end Crypto.BlsFp2SquareStandard.X86_64
