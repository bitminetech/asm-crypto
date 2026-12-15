import Proofs.BlsAggregateKeys.X86Validate
import Proofs.BlsAggregateKeys.X86Branches
import Proofs.BlsAggregateKeys.Operands

namespace Crypto.BlsAggregateKeys.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.BlsG1Double (pointValue coordinates readPoint onCurve)
open Crypto.BlsG1AddAffine (inputRegion readAffine)
open Crypto.BlsG1AddAffine.X86_64 (layout)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey BlsError)

set_option maxRecDepth 20000
set_option maxHeartbeats 5200000

variable {adx : Bool} {base : Val}

structure Accepted (s : Session adx base) (i : Nat) (p q : G1 Fp) (t : Cpu) : Prop where
  active : Active s t
  pc : t.rip = base + 232#64
  regs : Registers s.cpu i t
  point : readPoint (byteView t.mem) ((layoutAt s.cpu).low + 144#64) = BlsG1Uncompress.encodePoint q
  value : pointValue (byteView t.mem) (layoutAt s.cpu).low = coordinates p

structure Adding (s : Session adx base) (i : Nat) (k : BLSPubkey) (p q : G1 Fp) (t : Cpu) : Prop where
  path : ∃ e, s.path s.cpu e t
  stack : t.regs.get .rsp = s.cpu.regs.get .rsp - 496#64
  live : t.ms = none
  memory : Preserves (layoutAt s.cpu) (byteView (pushedMemory s.cpu 6)) (byteView t.mem)
  pc : t.rip = addBase base
  link : t.mem.readSize .q (t.regs.get .rsp) = base + 257#64
  regs : Registers s.cpu i t
  areas : AddRegions (layoutAt s.cpu) 288 (addStack s.cpu) (BlsG1AddAffine.X86_64.layout t)
  operands : Operands (BlsG1AddAffine.X86_64.layout t) (byteView t.mem) p k q

structure Added (s : Session adx base) (i : Nat) (p : G1 Fp) (t : Cpu) : Prop where
  active : Active s t
  pc : t.rip = base + 257#64
  regs : Registers s.cpu i t
  value : pointValue (byteView t.mem) ((layoutAt s.cpu).low + 288#64) = coordinates p

structure Returning (s : Session adx base) (status : Address) (t : Cpu) : Prop where
  active : Active s t
  pc : t.rip = base + 551#64
  statusEq : t.regs.get .rax = status


variable {s : Session adx base} {t : Cpu} {i : Nat} {k : BLSPubkey} {p q : G1 Fp}

theorem Session.addr (s : Session adx base) (i : Nat) (h : i < Crypto.Keccak256.byteLength instructions) :
    canonical (base + BitVec.ofNat 64 i) = true :=
  s.res.canonical _ (.inl (.inl (.inl (.inl (caller_region_contains_offset _ s.res.imageValid i h)))))

theorem Validated.gated (r : Validated s i k p t) :
    s.path t (parentTrace gate t) (execute gate t) ∧ Active s (execute gate t) ∧ Branch t (execute gate t) := by
  have target : canonical (t.rip+328#64) = true := by
    rw [r.pc,BitVec.add_assoc]
    exact s.addr 551 (by decide +kernel)
  have z := branch t r.active.live target
  have run := embed_main (adx := adx) (gate_path r.pc r.active.code s.res.code r.active.live target)
  exact ⟨run,r.active.next run (by rw [z.regs]) z.live z.mem,z⟩

theorem Validated.invalid (r : Validated s i k p t) {e : BlsError}
    (bad : G1.keyValidatePoint k = .error e) : Returning s 5#64 (execute gate t) := by
  have value := r.status.trans (rejected bad).2
  obtain ⟨_,a,z⟩ := r.gated
  refine ⟨a,?_,?_⟩
  · rw [z.pc,value,if_neg (by decide : (5#64) ≠ 0#64),r.pc,BitVec.add_assoc];rfl
  · rw [z.regs];exact value

theorem Validated.valid (r : Validated s i k p t) (good : G1.keyValidatePoint k = .ok q) :
    Accepted s i p q (execute gate t) := by
  have value := r.status.trans (checked good).2
  obtain ⟨_,a,z⟩ := r.gated
  refine ⟨a,?_,?_,?_,?_⟩
  · rw [z.pc,value,if_pos rfl,r.pc,BitVec.add_assoc];rfl
  · constructor <;> rw [z.regs]
    · exact r.regs.output
    · exact r.regs.key
    · exact r.regs.count
  · rw [z.mem];exact r.point _ (checked good).1
  · rw [z.mem];exact r.value

private theorem affine_agree {m n : Arm64.Memory} {l : BlsG1AddAffine.Layout}
    (v : (inputRegion l true).Valid)
    (eq : ∀ p, (inputRegion l true).Contains p → m.cells p = n.cells p) :
    readAffine m l.second = readAffine n l.second := by
  have x := words_of_same_cells _ v (by change 48 ≤ 96;decide) eq
  have fits : 48+48 ≤ (inputRegion l true).bytes := by change 48+48 ≤ 96; decide
  have y := words_of_same_cells _ (regionSlice_valid _ _ _ v fits) (by exact Nat.le_refl _)
    (fun p h => eq p (regionSlice_inside _ _ _ v fits p h))
  unfold readAffine
  change BlsFpNeg.ARM64.readWords m l.second = BlsFpNeg.ARM64.readWords n l.second at x
  change BlsFpNeg.ARM64.readWords m (l.second+48) = BlsFpNeg.ARM64.readWords n (l.second+48) at y
  rw [x,y]

theorem Accepted.add (r : Accepted s i p q t) (curve : onCurve p)
    (good : G1.keyValidatePoint k = .ok q) :
    s.path t (addTrace t) (addEntry base t) ∧ Adding s i k p q (addEntry base t) := by
  obtain ⟨_,before⟩ := r.active.path
  have run := embed_main (adx := adx) (add_path base t s.rights r.pc r.active.live
    s.res.addTarget r.active.code s.res.code r.active.push_write)
  obtain ⟨pc,sp,src,dst,res,out,key,num,mem,live⟩ := add_entry base t r.pc r.active.live
  have lo : t.regs.get .rsp = (layoutAt s.cpu).low := r.active.stack
  have g := s.res.placed.good
  have areas := add_regions s.cpu g (BlsG1AddAffine.X86_64.layout (addEntry base t)) (src.trans lo)
    (dst.trans (congrArg (· + 144#64) lo)) (res.trans (congrArg (· + 288#64) lo))
  have keep := r.active.pushed _ mem
  obtain ⟨held,point⟩ := Preserves.validate g (fun x off _ => keep x off)
  refine ⟨run,⟨_,before.append run⟩,?_,live,r.active.memory.trans held,pc,?_,
    ⟨out.trans r.regs.output,key.trans r.regs.key,num.trans r.regs.count⟩,areas,
    ⟨curve,good,?_,?_⟩⟩
  · rw [sp,r.active.stack];bv_omega
  · rw [sp,mem,Crypto.X86_64.read64_write64];rfl
  · rw [areas.first,point];exact r.value
  · rw [affine_agree (areas.source_valid true)
      (fun x hit => keep x (fun h => g.callee_workspace x ⟨h,areas.source_inside true x hit⟩)),
      areas.second]
    exact affine_of_point r.point

end Crypto.BlsAggregateKeys.X86_64
