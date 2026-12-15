import Proofs.BlsKeyCacheFill.X86Session

set_option maxRecDepth 21000
set_option maxHeartbeats 6200000

namespace Crypto.BlsKeyCacheFill.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointValue coordinates readPoint)
open Crypto.BlsG1Uncompress.X86_64 (callerEncoded callerInput callerOutput callerPoint)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes)
open Crypto.BlsKeyValidatePoint.X86_64 (byteView_cells)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey)

variable {adx : Bool} {base : Val} {s b : Session adx base} {a c t u : Cpu} {i : Nat}

structure Validating (s : Session adx base) (i : Nat) (a t : Cpu) : Prop where
  entry : Entered base s.cpu t
  path : ∃ e, s.path s.cpu e t
  called : Called base (request s.cpu) i a t
  active : Active s a

structure Checked (s : Session adx base) (i : Nat) (a u : Cpu) : Prop where
  result : Validated base (request s.cpu) i (layoutAt s.cpu) a u
  saved : Intact (layoutAt s.cpu) (byteView a.mem) (byteView u.mem)
  outside : Outside (layoutAt s.cpu).area (byteView a.mem) (byteView u.mem)

theorem Active.validate (r : Active s a) (k : Called base (request s.cpu) i a t)
    (hi : (request s.cpu).active i) {e} (run : s.path a e t) : Validating s i a t := by
  obtain ⟨_,before⟩ := r.path
  refine ⟨⟨k.pc,k.live.trans r.live,?_,k.output.trans r.stack,⟨i,hi,?_⟩,?_⟩,⟨_,before.append run⟩,k,r⟩
  · rw [k.stack,r.stack,BitVec.sub_sub]
    rfl
  · unfold callerInput
    rw [k.input]
    rfl
  · rw [k.stack,k.memory,Crypto.X86_64.read64_write64]
    rfl

theorem Session.space (s : Session adx base) (hi : (request s.cpu).active i) :
    Space (request s.cpu) i (layoutAt s.cpu) :=
  ⟨s.res.valid,hi,stack_good s.cpu s.res.room,s.res.apart⟩

theorem Validating.bytes (v : Validating s i a t) (hi : (request s.cpu).active i) :
    callerEncoded t = (request s.cpu).keyAt (byteView a.mem) i := by
  rw [callerEncoded,v.called.input,←read_word_bytes]
  have room := s.space hi
  have held := (room.child (fun p off _ => v.active.pushed _ v.called.memory p off)).1
  exact (Held.of_outside held room.valid room.apart).key room.valid hi

abbrev validationPath (s : Session adx base) (t : Cpu) :=
  LinkedReplay (BlsKeyValidatePoint.X86_64.family adx (validateBase base))
    (childAuthority adx base s.cpu t s.actual) t

theorem widen_child {e} (walk : validationPath s t e u) : s.path t e u :=
  embed_validate (BlsKeyValidatePoint.X86_64.weaken walk
    (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1))

theorem Validating.finish (r : Validating s i a t) (hi : (request s.cpu).active i) {e}
    (run : validationPath s t e u) (z : BlsKeyValidatePoint.X86_64.Result t u) : Checked s i a u := by
  obtain ⟨_,work,_,pt⟩ := child_regions r.entry
  have room := s.space hi
  have changed (x : Val) (off : ¬(layoutAt s.cpu).callee.Contains x)
      (away : ¬(⟨(layoutAt s.cpu).low,144⟩ : Region).Contains x) :
      (byteView u.mem).cells x = (byteView a.mem).cells x := by
    refine Eq.trans ?_ (r.active.pushed _ r.called.memory _ off)
    apply byteView_cells
    apply run.keeps_unwritable
    intro w
    rcases w.2 with h|h
    · rw [work] at h
      exact off (room.good.subset 0 2504 0 2512 (by decide) (by decide)
        (by change 0+2512 ≤ 2712;decide) _ h)
    · rw [pt] at h
      rw [←Crypto.BlsEthAggregatePubkeys.Stack.accumulator_eq] at away
      exact away h
  obtain ⟨outside,saved⟩ := room.child changed
  have keep := Held.of_outside outside room.valid room.apart
  have k := r.called.slot
  have regs : InSlot (request s.cpu) i u :=
    ⟨⟨(z.abi.saved 0).trans k.keys,(z.abi.saved 1).trans k.index,(z.abi.saved 3).trans k.bound,
      (z.abi.saved 2).trans k.cache⟩,(z.abi.saved 4).trans k.key,(z.abi.saved 5).trans k.entry⟩
  refine ⟨⟨regs,z.abi.returnPC.trans r.entry.link,?_,keep,z.status.trans (congrArg _ (r.bytes hi)),?_,
    z.abi.live.trans r.active.live.symm⟩,saved,outside⟩
  · rw [z.abi.stack,r.entry.stack]
    change _ = s.cpu.regs.get .rsp - 200#64
    bv_omega
  · intro q h
    have val := z.success q (by rw [r.bytes hi,← keep.key room.valid hi];exact h)
    unfold callerPoint at val
    rw [r.entry.scratch] at val
    exact val

theorem validate_pair {x : Cpu} (same : Public s.cpu b.cpu)
    (hi : (request s.cpu).active i)
    (key : (request s.cpu).keyAt (byteView a.mem) i = (request b.cpu).keyAt (byteView c.mem) i)
    (left : Validating s i a t) (right : Validating b i c x) :
    ∃ e u y, s.path t e u ∧ b.path x e y ∧
      e.length ≤ BlsKeyValidatePoint.X86_64.instructionBound adx ∧
      Checked s i a u ∧ Checked b i c y := by
  have hj := (show (request b.cpu).active i by rw [←same.layout];exact hi)
  obtain ⟨_,l⟩ := left.path
  obtain ⟨_,r⟩ := right.path
  have publicArgs : BlsKeyValidatePoint.X86_64.SamePublic t x := by
    refine ⟨?_,?_,?_,left.entry.link.trans right.entry.link.symm,(left.bytes hi).trans (key.trans (right.bytes hj).symm)⟩
    · rw [left.entry.stack,right.entry.stack,same.stack]
    · rw [left.called.input,right.called.input,same.layout]
    · rw [left.entry.scratch,right.entry.scratch,same.stack]
  obtain ⟨e,u,y,a,d,n,f,g⟩ := BlsKeyValidatePoint.X86_64.paired_serial
    (admit s.res left.entry l) (admit b.res right.entry r) publicArgs
  exact ⟨e,u,y,widen_child (s := s) a,widen_child (s := b) d,n,left.finish hi a f,right.finish hj d g⟩

#print axioms validate_pair
end Crypto.BlsKeyCacheFill.X86_64
