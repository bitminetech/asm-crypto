import Proofs.BlsAggregateKeys.X86SetupPublic
import Proofs.BlsAggregateKeys.X86Finish

namespace Crypto.BlsAggregateKeys.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute)
open EthLib.Cryptography.Bls (G1)

set_option maxRecDepth 21000
set_option maxHeartbeats 4900000

variable {adx : Bool} {base : Val} (s : Session adx base)

theorem Session.pool_grant (i : Fin 6) :
    ReadWord s.rights (base+37352#64+BitVec.ofNat 64 (8 * i.val)) := by
  intro j hj
  have ov : (oneLiteral base).Valid := by rw [← s.res.pc];exact s.res.placed.pool
  rw [BitVec.add_assoc (base+37352#64),← BitVec.ofNat_add]
  exact s.read _ (.inr (.inl (.inr (.inl (caller_region_contains_offset _ ov _
    (by change 8 * i.val+j < 48;omega))))))

theorem Session.empty (nil : (header s.cpu).count = 0) :
    let t := afterCapture s.cpu
    s.path s.cpu (parentTrace capture s.cpu ++ parentTrace emptyList t) (execute emptyList t) ∧
    Returning s 9#64 (execute emptyList t) ∧ t.rip = base+569#64 := by
  obtain ⟨initial,f,a⟩ := s.enter
  have pc : (afterCapture s.cpu).rip = base+569#64 := by rw [f.pc,if_pos nil,s.res.pc]
  have target : canonical ((afterCapture s.cpu).rip - 18#64) = true := by
    rw [pc,show base+569#64-18#64 = base+551#64 by bv_omega]
    exact s.addr 551 (by decide +kernel)
  have run := embed_main (adx := adx) (empty_path pc a.code s.res.code a.live target)
  obtain ⟨status,sp,mem,live,loc⟩ := empty_effect _ a.live target
  refine ⟨initial.append run,⟨a.next run sp live mem,?_,status⟩,pc⟩
  rw [loc,pc];bv_omega

theorem Session.start (nonempty : (header s.cpu).count ≠ 0) :
    let t := afterCapture s.cpu
    s.path s.cpu (parentTrace capture s.cpu ++ parentTrace setup t) (prepared t) ∧
    Ready s 0 (list s.cpu) G1.zero (prepared t) ∧ t.rip = base + 40#64 ∧
    InitSpace (t.regs.get .rsp) (base+37352#64) ∧
    ∀ i : Fin 18, WriteWord s.rights (t.regs.get .rsp+BitVec.ofNat 64 (8 * i.val)) := by
  obtain ⟨initial,f,a⟩ := s.enter
  let t := afterCapture s.cpu
  have pc : t.rip = base+40#64 := by rw [show t = afterCapture s.cpu from rfl,f.pc,if_neg nonempty,s.res.pc]
  have v := s.res.placed
  have lo : t.regs.get .rsp = (layoutAt s.cpu).low := f.stack
  have space : InitSpace (t.regs.get .rsp) (base+37352#64) := by
    have z := init_space (f := layoutAt s.cpu) (h := header s.cpu) (out := output s.cpu) (one := oneLiteral s.cpu.rip) v
    rw [lo]
    change InitSpace _ (s.cpu.rip+37352#64) at z
    rw [s.res.pc] at z
    exact z
  have write : ∀ i : Fin 18, WriteWord s.rights (t.regs.get .rsp+BitVec.ofNat 64 (8 * i.val)) := by
    rw [lo]
    intro i j hj
    exact s.write _ (.inl (v.good.inside _ _ v.good.workspace_fits _
      (v.good.acc_inside _ (point_hit v.acc.1 i.isLt hj))))
  have run := embed_main (adx := adx) (init_path t base pc f.live space s.rights a.code s.res.code s.pool_grant write)
  obtain ⟨mem,stack,loc,live,out,key,num⟩ := prepare_effect t base pc f.live space s.rights write
  have full := initial.append run
  have lit : literal (byteView s.cpu.mem) (oneLiteral s.cpu.rip).base := by rw [s.res.pc];exact s.res.one
  have held : byteView t.mem = byteView (Crypto.HMACSHA256.X86_64.pushedMemory s.cpu 6) :=
    congrArg _ f.memory
  rw [held,lo,← show s.cpu.rip+37352#64 = base+37352#64 by rw [s.res.pc]] at mem
  obtain ⟨frame,value⟩ := started _ v lit _ mem
  refine ⟨full,⟨⟨⟨_,full⟩,stack.trans f.stack,live,frame⟩,loc,⟨out.trans f.output,?_,num.trans f.count⟩,
    rfl,value⟩,pc,space,write⟩
  rw [key]
  change (afterCapture s.cpu).regs.get .r12 + (afterCapture s.cpu).regs.get .rbx = _
  rw [f.offset,f.source,BitVec.add_comm]
  simp only [Header.slot,Crypto.HMACSHA256.regionSlice,Header.region,Nat.mul_zero,Nat.add_zero]
  rfl

end Crypto.BlsAggregateKeys.X86_64
