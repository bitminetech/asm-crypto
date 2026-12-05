import Proofs.BlsFp2MulFp.X86Complete

namespace Crypto.BlsFp2MulFp.X86_64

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
  dst : s.regs.get .rdi = t.regs.get .rdi
  input : s.regs.get .rsi = t.regs.get .rsi
  scalar : s.regs.get .rdx = t.regs.get .rdx
  link : s.mem.readSize .q (linkRegion s).base = t.mem.readSize .q (linkRegion t).base

theorem SamePublic.layout {s t : Cpu} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsFp2MulFp.X86_64.layout stackRegion
  rw [same.sp, same.dst, same.input, same.scalar]

private theorem moves (q : Cpu) (live : q.ms = none) :
    observations [Crypto.BlsFpMul.X86_64.mov .rbx .rdi, Crypto.BlsFpMul.X86_64.mov .rbp .rsi,
        Crypto.BlsFpMul.X86_64.mov .r12 .rdx] q =
      [(q.rip, Crypto.BlsFpMul.X86_64.mov .rbx .rdi, []),
       (q.rip + 3#64, Crypto.BlsFpMul.X86_64.mov .rbp .rsi, []),
       (q.rip + 6#64, Crypto.BlsFpMul.X86_64.mov .r12 .rdx, [])] := by
  change observations [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx] q = _
  simp only [observations]
  have nextLive : (step (move .rbx .rdi) q).ms = none := by
    rw [move_effect _ .rbx .rdi live]
    exact live
  rw [move_effect _ .rbp .rsi nextLive, move_effect _ .rbx .rdi live]
  rw [BitVec.add_assoc]
  rfl

set_option maxRecDepth 14000 in
private theorem entry_public {s t : Cpu} (same : SamePublic s t) (ls : s.ms = none) (lt : t.ms = none) :
    observations capture s = observations capture t := by
  rw [capture, observations_append, observations_append, caller_enter_public 8#64 4 same.pc same.sp ls lt,
    caller_enter_execution _ _ _ ls, caller_enter_execution _ _ _ lt]
  have one := entered_caller_state s 8#64 4
  have two := entered_caller_state t 8#64 4
  have readyS := one.1.trans ls
  have readyT := two.1.trans lt
  have pc : (enteredCaller s 8#64 4).rip = (enteredCaller t 8#64 4).rip := by rw [one.2.1, two.2.1, same.pc]
  rw [moves _ readyS, moves _ readyT, pc]

private theorem args_public (site : Site) {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    observations (arguments site) s = observations (arguments site) t := by
  cases site <;> simp (config := {decide := true}) [arguments, address, observations, ctrAccesses, lea_reg, ls, lt, pc,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

private theorem leaf_public {s t a b : Cpu} {e f : List Event}
    (same : SamePublic s t) (addresses : Crypto.BlsFpMul.X86_64.PublicPointers a b)
    (x : LeafObservation s a e) (y : LeafObservation t b f) : e = f := by
  have target : Image.montgomery.address s = Image.montgomery.address t := by
    simp only [Image.address, x86Callee, same.pc]
  obtain ⟨inA, ea⟩ := x
  obtain ⟨inB, eb⟩ := y
  rw [← target] at inB
  rw [ea, eb]
  exact Crypto.BlsFpMul.X86_64.public_trace inA inB addresses

set_option maxRecDepth 17000 in
set_option maxHeartbeats 7000000 in
private theorem site_public (site : Site) {s t a b : Cpu} {e f : List Event}
    (same : SamePublic s t) (pa : Pointers s a) (pb : Pointers t b)
    (pcA : a.rip = s.rip + BitVec.ofNat 64 (prepareOffset site))
    (pcB : b.rip = t.rip + BitVec.ofNat 64 (prepareOffset site))
    (la : a.ms = none) (lb : b.ms = none)
    (el : SiteObservation site s a e) (er : SiteObservation site t b f) : e = f := by
  have ca := prepare_call site s a la
  have cb := prepare_call site t b lb
  have callerSP : a.regs.get .rsp = b.regs.get .rsp := by rw [pa.stack, pb.stack, same.sp]
  have callerPC : a.rip = b.rip := by rw [pcA, pcB, same.pc]
  have dst : (actualEntry site s a).regs.get .rdi = (actualEntry site t b).regs.get .rdi := by
    rw [ca.destination, cb.destination, pa.destination, pb.destination, same.layout]
  have left : (actualEntry site s a).regs.get .rsi = (actualEntry site t b).regs.get .rsi := by
    rw [ca.left, cb.left, pa.left, pb.left, same.layout]
  have right : (actualEntry site s a).regs.get .rdx = (actualEntry site t b).regs.get .rdx := by
    rw [ca.right, cb.right, pa.scalar, pb.scalar, same.layout]
  have pointers : Crypto.BlsFpMul.X86_64.PublicPointers (actualEntry site s a) (actualEntry site t b) := by
    refine ⟨?_, dst, left, right⟩
    rw [ca.stack, cb.stack, callerSP]
  have argPC : (actualArgs site a).rip = (actualArgs site b).rip := by
    rw [args_pc site s a la pcA, args_pc site t b lb pcB, same.pc]
  have argSP : (actualArgs site a).regs.get .rsp = (actualArgs site b).regs.get .rsp := by
    rw [(prepare site a la).sp, (prepare site b lb).sp, callerSP]
  have call : callEvent site (actualArgs site a) = callEvent site (actualArgs site b) := by
    simp only [callEvent, argPC, argSP]
  obtain ⟨x, one, rfl⟩ := el
  obtain ⟨y, two, rfl⟩ := er
  have leaf := leaf_public same pointers one two
  simp only [siteHead, args_public site callerPC la lb, call, leaf]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7500000 in
theorem public_trace {base : Val} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {e f : List Event} (one : CallObservation a.cpu a.authority e) (two : CallObservation b.cpu b.authority f) :
    e = f := by
  obtain ⟨ea, bodyA, rfl⟩ := one
  obtain ⟨eb, bodyB, rfl⟩ := two
  obtain ⟨lA, hA, lowA, highA, rfl⟩ := bodyA.proof
  obtain ⟨lB, hB, lowB, highB, rfl⟩ := bodyB.proof
  obtain ⟨_, _, ⟨ra⟩, _⟩ := run_body a
  obtain ⟨_, _, ⟨rb⟩, _⟩ := run_body b
  have low := site_public .low same (pointers_captured _ a.live) (pointers_captured _ b.live)
    (capture_pc _ a.live) (capture_pc _ b.live) (capture_live _ a.live) (capture_live _ b.live) lowA lowB
  have high := site_public .high same ra.low.pointers rb.low.pointers ra.low.pc rb.low.pc ra.low.live rb.low.live highA highB
  have pc : (afterBody a.cpu).rip = (afterBody b.cpu).rip := by rw [ra.high.pc, rb.high.pc, x86Resume, x86Resume, same.pc]
  have sp : (afterBody a.cpu).regs.get .rsp = (afterBody b.cpu).regs.get .rsp := by
    rw [ra.high.pointers.stack, rb.high.pointers.stack, same.sp]
  rw [entry_public same a.live b.live, low, high,
    caller_return_public 8#64 4 pc sp ra.high.live rb.high.live]

end Crypto.BlsFp2MulFp.X86_64
