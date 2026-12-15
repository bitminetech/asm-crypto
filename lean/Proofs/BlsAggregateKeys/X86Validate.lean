import Proofs.BlsAggregateKeys.X86Session

set_option maxRecDepth 21000
set_option maxHeartbeats 6200000

namespace Crypto.BlsAggregateKeys.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (pointValue coordinates readPoint)
open Crypto.BlsG1Uncompress.X86_64 (callerEncoded callerInput callerOutput callerPoint)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes)
open Crypto.BlsKeyValidatePoint.X86_64 (byteView_cells)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey)

variable {adx : Bool} {base : Val} {s b : Session adx base} {t u : Cpu}
  {i : Nat} {k : BLSPubkey} {tail : Keys} {p : G1 Fp}

structure Validating (s : Session adx base) (i : Nat) (k : BLSPubkey) (p : G1 Fp) (t : Cpu) : Prop where
  entry : Entered base s.cpu t
  path : ∃ e, s.path s.cpu e t
  memory : Preserves (layoutAt s.cpu) (Crypto.X86_64.byteView (Crypto.HMACSHA256.X86_64.pushedMemory s.cpu 6)) (byteView t.mem)
  regs : Registers s.cpu i t
  input : t.regs.get .rdi = ((header s.cpu).slot i).base
  bytes : callerEncoded t = k
  value : pointValue (byteView t.mem) (layoutAt s.cpu).low = coordinates p

structure Validated (s : Session adx base) (i : Nat) (k : BLSPubkey) (p : G1 Fp) (t : Cpu) : Prop where
  active : Active s t
  pc : t.rip = base + 223#64
  regs : Registers s.cpu i t
  status : t.regs.get .rax = BlsKeyValidatePoint.status k
  point : ∀ q, BlsKeyValidatePoint.reference k = some q →
    readPoint (byteView t.mem) ((layoutAt s.cpu).low + 144#64) = q
  value : pointValue (byteView t.mem) (layoutAt s.cpu).low = coordinates p

theorem Ready.validate (r : Ready s i (k::tail) p t) :
    s.path t (validateTrace t) (validateEntry base t) ∧
      Validating s i k p (validateEntry base t) := by
  obtain ⟨_,before⟩ := r.active.path
  have path := embed_main (adx := adx) (validate_path base t s.rights r.pc r.active.live
    s.res.validateTarget r.active.code s.res.code r.active.push_write)
  obtain ⟨pc,sp,src,dst,out,key,num,mem,live⟩ := validate_entry base t r.pc r.active.live
  have ptr := src.trans r.regs.key
  have c : Header.Cursor (header s.cpu) (byteView s.cpu.mem) i k tail := ⟨r.suffix⟩
  have keep := r.active.pushed _ mem
  obtain ⟨held,point⟩ := Preserves.validate s.res.placed.good (fun x off _ => keep x off)
  have stable := r.active.memory.trans held
  refine ⟨path,⟨pc,live,?_,?_,⟨i,c.inside,?_⟩,?_⟩,⟨_,before.append path⟩,stable,
    ⟨out.trans r.regs.output,key.trans r.regs.key,num.trans r.regs.count⟩,ptr,?_,point.trans r.value⟩
  · rw [sp,r.active.stack]; bv_omega
  · rw [dst,r.active.stack]
  · unfold callerInput
    rw [ptr]
    rfl
  · rw [sp,mem,Crypto.X86_64.read64_write64]
  · rw [callerEncoded,ptr,← read_word_bytes]
    exact c.read s.res.placed.input ((saved_frame _ s.res.placed.good).input s.res.placed stable)

abbrev validationPath (s : Session adx base) (t : Cpu) :=
  LinkedReplay (BlsKeyValidatePoint.X86_64.family adx (validateBase base))
    (childAuthority adx base s.cpu t s.actual) t

theorem widen_child {e} (walk : validationPath s t e u) : s.path t e u :=
  embed_validate (BlsKeyValidatePoint.X86_64.weaken walk
    (fun _ h => h.1) (fun _ h => h.1) (fun _ h => h.1))

theorem Validating.finish (r : Validating s i k p t) {e}
    (run : validationPath s t e u) (z : BlsKeyValidatePoint.X86_64.Result t u) :
    Validated s i k p u := by
  obtain ⟨_,before⟩ := r.path
  obtain ⟨_,work,_,pt⟩ := child_regions r.entry
  have changed (x : Val) (off : ¬(layoutAt s.cpu).callee.Contains x)
      (away : ¬(layoutAt s.cpu).point.Contains x) : (byteView u.mem).cells x = (byteView t.mem).cells x := by
    apply byteView_cells
    apply run.keeps_unwritable
    intro w
    rcases w.2 with h|h
    · rw [work] at h
      exact off (s.res.placed.good.subset 0 2504 0 2512 (by decide) (by decide)
        (by change 0+2512 ≤ 3000;decide) _ h)
    · rw [pt] at h
      exact away h
  obtain ⟨stable,kept⟩ := Preserves.validate s.res.placed.good changed
  refine ⟨⟨⟨_,before.append (widen_child (s := s) run)⟩,?_,z.abi.live,r.memory.trans stable⟩,
    z.abi.returnPC.trans r.entry.link,
    ⟨(z.abi.saved 1).trans r.regs.output,(z.abi.saved 2).trans r.regs.key,
      (z.abi.saved 3).trans r.regs.count⟩,z.status.trans (congrArg _ r.bytes),?_,kept.trans r.value⟩
  · rw [z.abi.stack,r.entry.stack];bv_omega
  · intro q h
    have a := z.success q (by rw [r.bytes];exact h)
    unfold callerPoint at a
    rw [r.entry.scratch] at a
    exact a

theorem validate_pair {x : Cpu} (same : Public s.cpu b.cpu)
    (left : Validating s i k p t) (right : Validating b i k p x) :
    ∃ e u y, s.path t e u ∧ b.path x e y ∧
      e.length ≤ BlsKeyValidatePoint.X86_64.instructionBound adx ∧
      Validated s i k p u ∧ Validated b i k p y := by
  obtain ⟨_,l⟩ := left.path
  obtain ⟨_,r⟩ := right.path
  have publicArgs : BlsKeyValidatePoint.X86_64.SamePublic t x := by
    refine ⟨?_,?_,?_,left.entry.link.trans right.entry.link.symm,left.bytes.trans right.bytes.symm⟩
    · rw [left.entry.stack,right.entry.stack,same.stack]
    · rw [left.input,right.input,same.layout]
    · rw [left.entry.scratch,right.entry.scratch,same.stack]
  obtain ⟨e,u,y,a,d,n,f,g⟩ := BlsKeyValidatePoint.X86_64.paired_serial
    (admit s.res left.entry l) (admit b.res right.entry r) publicArgs
  exact ⟨e,u,y,widen_child (s := s) a,widen_child (s := b) d,n,left.finish a f,right.finish d g⟩

#print axioms validate_pair
end Crypto.BlsAggregateKeys.X86_64
