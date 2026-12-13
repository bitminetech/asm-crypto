import Proofs.BlsFp2MulStandard.X86Complete

namespace Crypto.BlsFp2MulStandard.X86_64

open Crypto.BlsFpPow.X86_64.Standard (zeroStatus cleared clear_effect)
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
  dst : s.regs.get .rdx = t.regs.get .rdx
  right : s.regs.get .rsi = t.regs.get .rsi
  input : s.regs.get .rdi = t.regs.get .rdi
  link : s.mem.readSize .q (linkRegion s).base = t.mem.readSize .q (linkRegion t).base

theorem SamePublic.layout {s t : Cpu} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsFp2MulStandard.X86_64.layout
  rw [same.sp, same.dst, same.right, same.input]

private theorem moves (q : Cpu) (live : q.ms = none) :
    observations [Crypto.BlsFpMul.X86_64.mov .rbp .rdi, Crypto.BlsFpMul.X86_64.mov .r12 .rsi,
      Crypto.BlsFpMul.X86_64.mov .rbx .rdx] q =
      [(q.rip, Crypto.BlsFpMul.X86_64.mov .rbp .rdi, []),
       (q.rip + 3#64, Crypto.BlsFpMul.X86_64.mov .r12 .rsi, []),
       (q.rip + 6#64, Crypto.BlsFpMul.X86_64.mov .rbx .rdx, [])] := by
  change observations [move .rbp .rdi, move .r12 .rsi, move .rbx .rdx] q = _
  simp only [observations]
  rw [move_effect _ .rbp .rdi live, move_effect _ .r12 .rsi (by exact live)]
  simp only [BitVec.add_assoc]; rfl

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

private def AddressInstruction (i : Instr) : Prop :=
  ∃ dst src off len, i = ⟨.lea .q dst (Crypto.ChaCha20.X86_64.fromReg src off), len⟩

private theorem address_instruction (dst : GPR) (p : Slot) : AddressInstruction (address dst p) := by
  cases p <;> exact ⟨_, _, _, _, rfl⟩

private theorem address_trace (ops : List Instr) {s t : Cpu}
    (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none)
    (shaped : ∀ i ∈ ops, AddressInstruction i) : observations ops s = observations ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨dst, src, off, len, rfl⟩ := shaped i (by simp)
    simp only [observations]
    rw [lea_reg _ _ _ _ _ ls, lea_reg _ _ _ _ _ lt]
    have tail := ih (s := {s with regs := s.regs.set dst (s.regs.get src + off), rip := s.rip + BitVec.ofNat 64 len})
      (t := {t with regs := t.regs.set dst (t.regs.get src + off), rip := t.rip + BitVec.ofNat 64 len})
      (congrArg (· + BitVec.ofNat 64 len) pc) ls lt
      (fun op h => shaped op (List.mem_cons_of_mem _ h))
    rw [tail]
    change (s.rip, _, []) :: _ = (t.rip, _, []) :: _
    rw [pc]

private theorem args_public (site : Site) {s t : Cpu} (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    observations (arguments site) s = observations (arguments site) t := by
  apply address_trace _ pc ls lt
  intro i h
  change i ∈ [address .rdi site.arguments.left, address .rsi site.arguments.right, address .rdx site.arguments.result] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> apply address_instruction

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
  have pointers : Crypto.BlsFpMul.X86_64.StandardCall.PublicPointers (actualEntry sha site s a) (actualEntry sha site t b) := by
    refine ⟨?_, ca.destination.trans ((addr _).trans cb.destination.symm),
      ca.left.trans ((addr _).trans cb.left.symm), ca.right.trans ((addr _).trans cb.right.symm)⟩
    rw [ca.stack, cb.stack, callerSP]
  have argPC : (prepared site a).rip = (prepared site b).rip := by
    rw [args_pc site s a la pcA, args_pc site t b lb pcB, same.pc]
  have argSP : (prepared site a).regs.get .rsp = (prepared site b).regs.get .rsp := by
    rw [(prepare site a la).sp, (prepare site b lb).sp, callerSP]
  have call : callEvent sha site (prepared site a) = callEvent sha site (prepared site b) := by
    simp only [callEvent, argPC, argSP]
  obtain ⟨x, one, rfl⟩ := el
  obtain ⟨y, two, rfl⟩ := er
  have leaf := leaf_public site.op same ca.callee cb.callee ca.live cb.live pointers one two
  simp only [siteHead, args_public site callerPC la lb, call, leaf]

private theorem finish_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    observations finish s = observations finish t := by
  change observations ([zeroStatus] ++ returnCode 200#64 7) s =
    observations ([zeroStatus] ++ returnCode 200#64 7) t
  rw [observations_append, observations_append]
  change observations [zeroStatus] s ++ observations _ (step zeroStatus s) =
    observations [zeroStatus] t ++ observations _ (step zeroStatus t)
  rw [clear_effect s ls, clear_effect t lt]
  have pos : (cleared s).rip = (cleared t).rip := by simp only [cleared, pc]
  have stack : (cleared s).regs.get .rsp = (cleared t).regs.get .rsp := by
    simpa only [cleared, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)] using sp
  have tail := caller_return_public 200#64 7 pos stack ls lt
  rw [tail]
  change [(s.rip, zeroStatus, [])] ++ _ = [(t.rip, zeroStatus, [])] ++ _
  rw [pc]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9500000 in
theorem public_trace {sha : Bool} {base : Val} (a b : Invocation sha base) (same : SamePublic a.cpu b.cpu)
    {e f : List Event} (one : CallObservation sha a.cpu a.authority e) (two : CallObservation sha b.cpu b.authority f) : e = f := by
  obtain ⟨ea, bodyA, rfl⟩ := one
  obtain ⟨eb, bodyB, rfl⟩ := two
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := bodyA.proof
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := bodyB.proof
  obtain ⟨_, _, ⟨ra⟩, _⟩ := run_body a
  obtain ⟨_, _, ⟨rb⟩, _⟩ := run_body b
  have h0 := site_public .leftSum same (pointers_captured _ a.live) (pointers_captured _ b.live)
    (capture_pc _ a.live) (capture_pc _ b.live) (capture_live _ a.live) (capture_live _ b.live) a0 b0
  have h1 := site_public .rightSum same ra.leftSum.pointers rb.leftSum.pointers
    ra.leftSum.pc rb.leftSum.pc ra.leftSum.live rb.leftSum.live a1 b1
  have h2 := site_public .cross same ra.rightSum.pointers rb.rightSum.pointers
    ra.rightSum.pc rb.rightSum.pc ra.rightSum.live rb.rightSum.live a2 b2
  have h3 := site_public .low same ra.cross.pointers rb.cross.pointers
    ra.cross.pc rb.cross.pc ra.cross.live rb.cross.live a3 b3
  have h4 := site_public .high same ra.low.pointers rb.low.pointers
    ra.low.pc rb.low.pc ra.low.live rb.low.live a4 b4
  have h5 := site_public .crossMinusLow same ra.high.pointers rb.high.pointers
    ra.high.pc rb.high.pc ra.high.live rb.high.live a5 b5
  have h6 := site_public .imaginary same ra.crossMinusLow.pointers rb.crossMinusLow.pointers
    ra.crossMinusLow.pc rb.crossMinusLow.pc ra.crossMinusLow.live rb.crossMinusLow.live a6 b6
  have h7 := site_public .real same ra.imaginary.pointers rb.imaginary.pointers
    ra.imaginary.pc rb.imaginary.pc ra.imaginary.live rb.imaginary.live a7 b7
  have pc : (afterBody sha a.cpu).rip = (afterBody sha b.cpu).rip := by
    rw [ra.real.pc, rb.real.pc, resume, resume, same.pc]
  have sp : (afterBody sha a.cpu).regs.get .rsp = (afterBody sha b.cpu).regs.get .rsp := by
    rw [ra.real.pointers.scratch, rb.real.pointers.scratch, same.layout]
  rw [entry_public same a.live b.live, h0, h1, h2, h3, h4, h5, h6, h7,
    finish_public pc sp ra.real.live rb.real.live]

end Crypto.BlsFp2MulStandard.X86_64
