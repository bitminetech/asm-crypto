import Proofs.KzgG1Lincomb.X86Ready
import Proofs.KzgG1Lincomb.X86Advance

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}


variable {c : Context}

def startOff (r : Request) := if r.size < required r.n then 627 else 63

structure Initialized (c : Context) (s : Cpu) : Prop where
  live : Live s
  memory : view s = savedMemory c.entry
  pc : s.rip = c.base + word (startOff c.req)
  stack : s.regs.get .rsp = c.frame.low
  result : s.regs.get .rbx = c.req.result
  points : s.regs.get .rbp = c.req.points
  count : s.regs.get .r12 = word c.req.n
  buf : s.regs.get .r13 = c.req.work + 8#64
  temp : s.regs.get .r14 = c.req.temp.base
  scalar : s.regs.get .rsi = c.req.scalars
  status : s.regs.get .rax = 1#64

private theorem space_word (r : Request) :
    37160#64 + (word r.n <<< 5) = word (required r.n) := by
  rw [Session.cursor_shift,word,word,show required r.n = 37160 + 32*r.n by unfold required;omega,
    BitVec.ofNat_add]

private theorem temp_word (r : Request) :
    r.work + (8#64 + (word r.n <<< 5)) = r.temp.base := by
  rw [Session.cursor_shift,Request.temp,Request.space,Crypto.HMACSHA256.regionSlice,
    Request.scratch,Nat.mul_zero,Nat.add_zero,BitVec.ofNat_add]
  <;> rfl

theorem initial_effect (h : Ready c c.entry) (alive : Live c.entry)
    (input : c.req.Inputs (view c.entry)) : Initialized c (captured c) := by
  have countRead := (h.headers input).1
  have workRead := (h.headers input).2
  have limit : required c.req.n < 2^64 := by
    have := h.layout.valid.fit
    unfold required;omega
  have cmp := Session.word_lt h.layout.valid.extent limit
  let u := Crypto.Poly1305.X86_64.enteredCaller c.entry 40#64 4
  have cap : captured c = execute pointers u := by
    rw [captured,capture_bytes,Crypto.Poly1305.X86_64.execute_append,
      Crypto.Poly1305.X86_64.caller_enter_execution _ _ _ alive]
  obtain ⟨live,pc,regs,mem⟩ := Crypto.Poly1305.X86_64.entered_caller_state c.entry 40#64 4
  have target : canonical (u.rip + 613#64) = true := by
    unfold u
    rw [pc,BitVec.add_assoc]
    apply (h.rights.code 627 _).1
    have size : Crypto.Keccak256.byteLength (instructions c.adx) = 642 := by cases c.adx <;> decide +kernel
    rw [size];decide
  obtain ⟨ok,m,loc,stack,result,points,count,buf,temp,scalar,status⟩ := pointer_effect u (live.trans alive) target
  have kept (r : GPR) (ne : GPR.rsp ≠ r) : u.regs.get r = c.entry.regs.get r := by
    unfold u
    rw [regs,Regs.get_set_ne _ _ _ _ ne]
  have cm : u.mem.readSize .q (u.regs.get .rdx) = word c.req.n := by
    rw [kept _ (by decide),show u.mem = _ from mem]
    rw [savedMemory,← Crypto.X86_64.byteView_read64] at countRead
    exact countRead
  have wm : u.mem.readSize .q (u.regs.get .rcx) = word c.req.size := by
    rw [kept _ (by decide),show u.mem = _ from mem]
    rw [savedMemory,← Crypto.X86_64.byteView_read64] at workRead
    exact workRead
  rw [cap]
  refine ⟨ok,by rw [view,m,show u.mem = _ from mem];rfl,?_,?_,result.trans (kept _ (by decide)),
    points.trans (kept _ (by decide)),count.trans cm,by rw [buf,kept _ (by decide)];rfl,?_,
    scalar.trans (kept _ (by decide)),status⟩
  · rw [loc,show u.rip = _ from pc,cm,wm,BitVec.add_comm (word c.req.n <<< 5) 37160#64,space_word,startOff]
    simp only [cmp]
    split <;> rw [BitVec.add_assoc] <;> rfl
  · rw [stack,show u.regs = _ from regs,Regs.get_set_same,Crypto.Poly1305.X86_64.callerStack,BitVec.sub_sub]
    rfl
  · rw [temp,cm,kept _ (by decide)];exact temp_word c.req

#print axioms initial_effect
end Crypto.Kzg.G1Lincomb.X86_64
