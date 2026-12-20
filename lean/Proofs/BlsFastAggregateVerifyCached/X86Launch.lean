import Proofs.BlsFastAggregateVerifyCached.X86ListPair
import Proofs.BlsFastAggregateVerifyCached.X86SeedPublic
import Proofs.BlsFastAggregateVerifyCached.X86Cursor
import Proofs.BlsFastAggregateVerifyCached.SumState

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


open Crypto.BlsFp2Mul (fieldRegion)
open Crypto.HMACSHA256 (regionSlice stackRegion)

open Crypto.BlsXmd.X86_64 (rd wr record)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
open Crypto.X86_64 (byteView_write64 byteView_read64)

def oneAt (base : Address) := base + BitVec.ofInt 64 x86OneDelta

theorem one_delta (base : Address) : oneAt base = base + 21576#64 := rfl

def initial (a : Cpu) := advanced (chosen (checked a))

structure Launch (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop extends Listing l msg dst base fast auth a where
  literal : Constant l (stack a) (memory a) (oneAt base)

  startRead : ∀ z, DataByte (rd (l.table.list.base+8)) z → canonical z = true ∧ auth.readable z
  read : ∀ i : Fin 6, ReadWord auth (oneAt base + BitVec.ofNat 64 (8 * i.val))
  write : ∀ i : Fin 18, WriteWord auth ((stack a).body + BitVec.ofNat 64 (8 * i.val))

theorem chosen_index (s : Cpu) : (chosen s).regs.get .rsi = s.regs.get .rsi := by
  simp (config := {decide := true}) [chosen,Regs.get_set_ne]

theorem advanced_live (s : Cpu) : (advanced s).ms = s.ms := rfl

theorem advanced_stack (s : Cpu) : (advanced s).regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) [advanced,Regs.get_set_ne]

theorem advanced_memory (s : Cpu) :
    memory (advanced s) = (memory s).write64 (s.regs.get .rsp+312) (s.regs.get .rax) :=
  byteView_write64 _ _ _

variable (h : Launch l msg dst base fast auth a)
include h

theorem Launch.stack_eq : (initial a).regs.get .rsp = (stack a).body := by
  rw [initial,advanced_stack,chosen_stack,h.entry.checked_stack]

theorem Launch.position (fit : l.fits) (more : l.table.indices ≠ []) :
    (initial a).rip = base + 113#64 := by
  have pos := h.entry.choice_pc h.valid h.table fit
  rw [if_neg more] at pos

  change (chosen (checked a)).rip + 15#64 = _
  rw [pos,BitVec.add_assoc]
  rfl

theorem Launch.live : (initial a).ms = none :=
  (advanced_live _).trans ((chosen_live _).trans h.entry.checked_live)

theorem Launch.room : InitSpace ((initial a).regs.get .rsp) (base + 21576#64) := by
  rw [h.stack_eq,← one_delta]
  have x : (⟨(stack a).body,144⟩ : Region).Valid ∧
      (⟨(stack a).body,144⟩ : Region).Disjoint (fieldRegion (oneAt base)) := by
    simpa only [regionSlice,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      h.literal.window h.entry.inputs 0 144 (by decide)
  have y := h.literal.window h.entry.inputs 48 144 (by decide)
  exact ⟨h.literal.valid,x.1,y.1,x.2,y.2⟩

theorem Launch.cursor : Wrapper.CursorAccess auth (chosen (checked a)) := by
  intro access hit
  simp only [cursorRows,chosen_stack,h.entry.checked_stack,chosen_index,h.entry.arg_indices,
    List.flatten_cons,List.flatten_nil,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · exact h.save 312 (by decide)
  · exact h.startRead

theorem Launch.extra : Local (stack a) 320 (memory (chosen (checked a))) (memory (initial a)) := by
  rw [initial,advanced_memory,chosen_stack,h.entry.checked_stack]
  exact (Local.refl _ _ _).put (off := 312) h.entry.inputs (by change 320 ≤ 376;decide) (by decide) _

theorem Launch.post : Frame (stack a) ((staging (checked a)).write64 l.output 0) (memory (initial a)) := by
  rw [← h.entry.cleared h.valid]
  exact h.extra.frame (by change 320 ≤ 376;decide) h.entry.inputs.room

theorem Launch.effect : Effect l (stack a) (memory a) (memory (initial a)) :=
  ((h.entry.before_clear.effect l).trans (h.entry.inputs.clear _)).trans (h.post.effect l)

#print axioms one_delta
#print axioms chosen_index
#print axioms advanced_stack
#print axioms advanced_memory
#print axioms Launch.stack_eq
#print axioms Launch.position
#print axioms Launch.live
#print axioms Launch.room
#print axioms Launch.cursor
#print axioms Launch.extra
#print axioms Launch.post
#print axioms Launch.effect

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
