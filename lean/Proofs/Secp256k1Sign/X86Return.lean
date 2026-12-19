import Proofs.Secp256k1ECDH.X86Prefix
import Proofs.Secp256k1Sign.Spills
import Proofs.Secp256k1Sign.X86ExitReplay

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (caller_leave_execution execute_append)
open Crypto.P256.PointLoad (read_word_on)
open Crypto.HMACSHA256.X86_64 (restoredState restored_stack_and_link restored_register
  restored_status restored_live frame_saved_word frame_saved_memory)
open Crypto.X86_64.Linked (LinkedReplay)
open ECDH.X86_64 (parentTrace trace_append)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

structure Restored (s u t : Cpu) : Prop where
  status : t.regs.get .rax = u.regs.get .rax
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  memory : t.mem = u.mem
  live : t.ms = none

def returnPath (a : Slots) := dispatch a ++ restoreCode

structure Completed (a : Slots) (s u t : Cpu) : Prop where
  output : Delivered (byteView u.mem) (byteView t.mem) (s.regs.get .rdx) (t.regs.get .rax) (Sign.finish a.value)
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none

structure ReturnReady (s u : Cpu) : Prop where
  stack : u.regs.get .rsp = s.regs.get .rsp - 1064#64
  out : u.regs.get .r14 = s.regs.get .rdx
  kept : Spills (byteView (framed s).mem) (byteView u.mem) (spills s).base (u.regs.get .r14) 56

attribute [local irreducible] runOps parentTrace framed

theorem restore_effect {base : Val} {a : Authority} {s u : Cpu} (c : Initial base a s)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 1064#64) (live : u.ms = none)
    {dst : Val} (kept : Spills (byteView (framed s).mem) (byteView u.mem) (spills s).base dst 56) :
    Restored s u (runOps restoreCode u) := by
  have returnedAt : u.regs.get .rsp + 1016#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have frameAt : u.regs.get .rsp + 1016#64 = (spills s).base := by
    rw [stack, spills_base]
    bv_omega
  have held q (inside : (returnSlot s).Contains q) :
      (byteView (framed s).mem).cells q = (byteView s.mem).cells q :=
    by simp only [byteView, Arm64.Memory.ofFn, framed_outside c q (fun near => c.frameReturn q ⟨near, inside⟩)]
  have link := read_word_on c.returnRead.valid held 0 (by change 8 ≤ 8; decide)
  change (byteView (framed s).mem).read64 (s.regs.get .rsp + 0#64) =
    (byteView s.mem).read64 (s.regs.get .rsp + 0#64) at link
  simp only [BitVec.add_zero, ← byteView_read64] at link
  have original : u.mem.readSize .q (s.regs.get .rsp) = (framed s).mem.readSize .q (s.regs.get .rsp) := by
    have preserved := kept.read 48 (by decide)
    rw [spills_base,show BitVec.ofNat 64 48 = 48#64 from rfl,BitVec.sub_add_cancel,
      ← byteView_read64,← byteView_read64] at preserved
    exact preserved
  have destination : canonical (u.mem.readSize .q (u.regs.get .rsp + 1016#64 + 48#64)) = true := by
    rw [returnedAt,original,link]
    exact c.returnCanonical
  have effect : runOps restoreCode u = restoredState u 1016#64 7 :=
    caller_leave_execution u 1016#64 7 live destination
  obtain ⟨sp, pc, restoredMem⟩ := restored_stack_and_link u 1016#64 7
  constructor
  · rw [effect, restored_status]
  · rw [effect, pc, returnedAt,original,link]
  · rw [effect, sp, stack]; bv_omega
  · intro i
    have preserved := kept.read (8 * (5 - i.val)) (by omega)
    rw [← byteView_read64,← byteView_read64] at preserved
    rw [effect, restored_register, frameAt,preserved,spills_base,(framed_effect s c.live).memory,
      ← frame_saved_memory .entry s]
    exact frame_saved_word .entry s i
  · rw [effect,restoredMem]
  · rw [effect,restored_live]; exact live

theorem return_effect {base auth s u a} (c : Initial base auth s) (h : AtExit a u) (r : ReturnReady s u) :
    Completed a s u (runOps (returnPath a) u) := by
  have d := dispatch_effect h
  have z := restore_effect c (d.stack.trans r.stack) d.live (r.kept.after d.result)
  rw [returnPath,execute_append]
  refine ⟨?_,z.pc,z.stack,z.saved,z.live⟩
  rw [z.memory,z.status,← r.out]
  exact d.result

theorem return_replay {os base auth s u a} (c : Initial base auth s) (h : AtExit a u) (r : ReturnReady s u)
    (pc : u.rip = base + 0x7b6#64) (code : BoundCode os base auth u) (access : ExitAccess auth u) :
    LinkedReplay (family os base) auth u (parentTrace (returnPath a) u) (runOps (returnPath a) u) := by
  have d := dispatch_effect h
  have path := dispatch_replay h pc code access
  have z := restore_effect c (d.stack.trans r.stack) d.live (r.kept.after d.result)
  have q : (runOps (dispatch a) u).rip = base + 0x8bb#64 := by rw [d.pc,pc,BitVec.add_assoc]; rfl
  have image := path.keeps_code ⟨code.rights.code,code.rights.separate⟩ code.loaded
  have last := fragment_replay (closing_checked os) q image code.rights
    (restore_grants c d.live (d.stack.trans r.stack)) z.live
  rw [returnPath,trace_append,execute_append]
  exact path.append last

theorem return_public {s t a b} (hs : AtExit a s) (ht : AtExit b t) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (pool : s.regs.get .r15 = t.regs.get .r15)
    (out : s.regs.get .r14 = t.regs.get .r14)
    (same : (Sign.finish a.value).status = (Sign.finish b.value).status) :
    parentTrace (returnPath a) s = parentTrace (returnPath b) t := by
  have x := dispatch_effect hs
  have y := dispatch_effect ht
  have back := restore_public (by rw [x.pc,y.pc,pc]) (by rw [x.stack,y.stack,sp]) x.live y.live
  rw [returnPath,returnPath,trace_append,trace_append,(dispatch_public hs ht pc sp pool out same).2,back]

private theorem return_cost (z : Slots) (s : Cpu) : (parentTrace (returnPath z) s).length ≤ 1024 := by
  rw [ECDH.X86_64.parent_trace_length,returnPath,dispatch]
  split <;> try split
  all_goals decide +kernel

theorem linked_return_pair {os base auth other s t u v a b}
    (c : Initial base auth s) (d : Initial base other t) (hs : AtExit a u) (ht : AtExit b v)
    (rs : ReturnReady s u) (rt : ReturnReady t v)
    (ps : u.rip = base + 0x7b6#64) (pt : v.rip = base + 0x7b6#64)
    (ls : BoundCode os base auth u) (lt : BoundCode os base other v)
    (vs : ExitAccess auth u) (vt : ExitAccess other v)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (pool : u.regs.get .r15 = v.regs.get .r15)
    (out : s.regs.get .rdx = t.regs.get .rdx)
    (same : (Sign.finish a.value).status = (Sign.finish b.value).status) :
    ∃ events, LinkedReplay (family os base) auth u events (runOps (returnPath a) u) ∧
      LinkedReplay (family os base) other v events (runOps (returnPath b) v) ∧
      events.length ≤ 1024 ∧ Completed a s u (runOps (returnPath a) u) ∧ Completed b t v (runOps (returnPath b) v) := by
  have x := return_replay c hs rs ps ls vs
  have y := return_replay d ht rt pt lt vt
  rw [return_public hs ht (ps.trans pt.symm) (by rw [rs.stack,rt.stack,sp]) pool
    (by rw [rs.out,rt.out,out]) same] at x
  exact ⟨_,x,y,return_cost b v,return_effect c hs rs,return_effect d ht rt⟩

end Crypto.Secp256k1.Sign.X86_64
