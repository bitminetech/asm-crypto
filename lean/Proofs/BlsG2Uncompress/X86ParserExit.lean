import Proofs.BlsG2Uncompress.X86BothParsers
import Proofs.BlsG2Uncompress.X86CallerABI

set_option maxRecDepth 25000
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

variable {high : Bool} {u v : Cpu} {ev : List Event}


structure FiniteHeader (a : Cpu) : Prop where
  compressed : (headerByte a).getLsbD 7 = true
  ordinary : (headerByte a).getLsbD 6 = false

theorem FiniteHeader.spec (h : FiniteHeader a) :
    reference (inputBytes a) =
      finitePath (inputBytes a)[0] (coefficient true a) (coefficient false a) := by
  have flags := header_facts (headerByte a)
  have head : (inputBytes a)[0] = UInt8.ofBitVec (headerByte a) := by
    unfold headerByte
    cases (inputBytes a)[0]; rfl
  refine finite_reference (inputBytes a) ?_ ?_
  · intro bad
    rw [head] at bad
    have miss := flags.1.mp bad
    rw [h.compressed] at miss
    exact Bool.noConfusion miss
  · rw [head]
    exact flags.2.1.mpr h.ordinary

theorem FiniteHeader.failure (h : FiniteHeader a) (bad : coefficient high a = none) :
    reference (inputBytes a) = none := by
  rw [h.spec]
  cases high
  · rw [bad]; cases coefficient true a <;> rfl
  · rw [bad]; rfl

def savedAt (s : Cpu) (i : Nat) := s.regs.get .rsp + 408#64 + BitVec.ofNat 64 (8 * i)

structure ReturnRoom (ra : Authority) (a : Cpu) : Prop where
  access : ReturnAccess ra a
  protectedWords : ∀ i ≤ 6, ∀ j < 8, ¬ra.writable (savedAt a i + BitVec.ofNat 64 j)

theorem ReturnRoom.word (room : ReturnRoom ra a) (h : Preserved ra a t) (i : Nat) (hi : i ≤ 6) :
    t.mem.readSize .q (savedAt a i) = a.mem.readSize .q (savedAt a i) := by
  apply Mem.readN_congr
  exact fun j hj => h _ (room.protectedWords i hi j hj)

theorem ReturnRoom.advance (room : ReturnRoom ra a) (h : Preserved ra a t)
    (sp : t.regs.get .rsp = a.regs.get .rsp) : ReturnAccess ra t := by
  refine ⟨?_, ?_⟩
  · rw [sp]
    have same : t.mem.readSize .q (a.regs.get .rsp + 408#64 + 48#64) =
        a.mem.readSize .q (a.regs.get .rsp + 408#64 + 48#64) := room.word h 6 (by decide)
    rw [same]; exact room.access.target
  · rw [sp]; exact room.access.reads

structure RejectionReady (base : Val) (a t : Cpu) : Prop where
  pc : t.rip = base + 0x5c3#64
  live : t.ms = none
  stack : t.regs.get .rsp = a.regs.get .rsp
  output : t.regs.get .rbp = a.regs.get .rbp

theorem Parsed.reject (h : Parsed base high a s t) (bad : coefficient high a = none) :
    RejectionReady base a t := ⟨h.pc_bad bad, h.live, h.stack, h.output⟩

structure Failed (a t : Cpu) : Prop where
  referenceFailed : reference (inputBytes a) = none
  status : t.regs.get .rax = 10#64
  stack : t.regs.get .rsp = a.regs.get .rsp + 408#64 + 48#64 + 8#64
  live : t.ms = none
  restored : Restored (a.regs.get .rsp) t

theorem RejectionReady.done (h : RejectionReady base a s) (bad : reference (inputBytes a) = none)
    (exit : ExitFacts false s t) : Failed a t :=
  ⟨bad, exit.status, by rw [exit.stack, h.stack], exit.live, by rw [← h.stack]; exact exit.restored⟩

theorem reject_finite (pair : HeaderPair fast base ra rb a b)
    (first : RejectionReady base a s) (second : RejectionReady base b t)
    (imageS : loaded (instructions fast) base s) (imageT : loaded (instructions fast) base t)
    (aa : ReturnAccess ra s) (ab : ReturnAccess rb t) (bad : reference (inputBytes a) = none) :
    ∃ ev, LinkedReplay (profileWrapperFamily fast base) ra s ev (execute (ReturnLane false) s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t ev (execute (ReturnLane false) t) ∧
      ev.length = 9 ∧ Failed a (execute (ReturnLane false) s) ∧ Failed b (execute (ReturnLane false) t) := by
  have cursor : StoreCursor fast base (returnOffset false) s t :=
    ⟨first.pc, second.pc, imageS, imageT, first.live, second.live,
      by rw [first.stack, second.stack, pair.cursor.stack],
      by rw [first.output, second.output, pair.cursor.output]⟩
  obtain ⟨_, p, q, n, x, y⟩ := cursor.finish false pair.ea pair.eb aa ab
  exact ⟨_, p, q, n, first.done bad x, second.done (by rw [← pair.data]; exact bad) y⟩

#print axioms FiniteHeader.spec
#print axioms FiniteHeader.failure
#print axioms ReturnRoom.word
#print axioms ReturnRoom.advance
#print axioms Parsed.reject
#print axioms RejectionReady.done
#print axioms reject_finite

end Crypto.BlsG2Uncompress.X86_64
