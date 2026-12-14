import Proofs.BlsG1AddAffine.X86ADXEmitGeneric
import Proofs.BlsFp12Conjugate.X86Copy
import Proofs.BlsG1Neg.X86CopyTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read byteView_read64 byteView_write64 DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word slice slice_valid slice_inside)
open Crypto.BlsFp12Conjugate.X86_64 (Copied src dst copyWord copy_word)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.BlsG1Double (pointRegion pointValue)
open X86 (step_mov_reg_mem)
open Crypto.ChaCha20.X86_64 (fromReg)

def affineCopySetup : List Instr :=
  [⟨.lea .q .rcx (fromReg .r12 0#64),4⟩,⟨.lea .q .rdx (fromReg .rbx 0#64),3⟩]

def affineCopy := affineCopySetup ++ (List.replicate 12 copyWord).flatten

theorem affine_copy_code : checkFragment 0x53 affineCopy = true := by decide +kernel

def affineCopied (s : Cpu) := execute affineCopy s

private def affineCopyStart (s : Cpu) := execute affineCopySetup s

structure AffineCopyReady {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base + 0x53#64
  stack : s.regs.get .rsp = (layout c.cpu).work
  output : s.regs.get .rbx = (layout c.cpu).destination
  second : s.regs.get .r12 = (layout c.cpu).second
  live : s.ms = none
  placed : Placed base s

structure AffineCopyDone {base : Val} (c : Invocation base) (s t : Cpu) : Prop where
  pc : t.rip = base+0x102#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  dest : t.regs.get .rbx = (layout c.cpu).destination
  memory : byteView t.mem = copyWords (byteView s.mem) (layout c.cpu).destination (layout c.cpu).second 12
  frame : ∀ p, ¬(copiedRegion (layout c.cpu).destination 12).Contains p → t.mem.read p = s.mem.read p

private theorem setup_affine {base : Val} {c : Invocation base} {s : Cpu} (ready : AffineCopyReady c s) :
    affineCopyStart s = {s with
      regs := (s.regs.set .rcx ((layout c.cpu).second)).set .rdx (layout c.cpu).destination
      rip := s.rip+7#64} := by
  unfold affineCopyStart affineCopySetup
  simp (config := {decide := true}) [execute,lea_reg,ready.live,ready.second,ready.output,Regs.get_set_ne,
    BitVec.add_assoc]

theorem copy_affine_path {base : Val} (c : Invocation base) {s : Cpu} (ready : AffineCopyReady c s) :
    LinkedReplay (family base) c.authority s (wrapperEvents affineCopy s) (affineCopied s) ∧
      AffineCopyDone c s (affineCopied s) := by
  let start := affineCopyStart s
  have setup := setup_affine ready
  have input : src start = (layout c.cpu).second := by
    change src (affineCopyStart s) = _
    rw [setup]
    simp (config := {decide := true}) [src,Regs.get_set_ne,Regs.get_set_same]
  have output : dst start = (layout c.cpu).destination := by
    change dst (affineCopyStart s) = _
    rw [setup]
    simp only [dst,Regs.get_set_same]
  have startLive : start.ms = none := (congrArg Cpu.ms setup).trans ready.live
  have startSp : start.regs.get .rsp = s.regs.get .rsp := by
    change (affineCopyStart s).regs.get .rsp = _
    rw [setup]
    simp (config := {decide := true}) [Regs.get_set_ne]
  have inputValid : (copiedRegion (layout c.cpu).second 12).Valid := c.sourceValid true
  have same : slice (pointRegion (layout c.cpu).destination) 0 96 = copiedRegion (layout c.cpu).destination 12 := by
    simp [slice,pointRegion,copiedRegion]
  have outValid : (copiedRegion (layout c.cpu).destination 12).Valid := same ▸
    slice_valid (pointRegion (layout c.cpu).destination) 0 96 c.outputValid (by change _ ≤ 144; decide) (by decide)
  have outInside (p : Val) (hit : (copiedRegion (layout c.cpu).destination 12).Contains p) :
      (pointRegion (layout c.cpu).destination).Contains p :=
    slice_inside _ 0 96 c.outputValid (by decide : 0+96 ≤ 144) (by decide) p (same.symm ▸ hit)
  have setupCopy (n : Nat) (fits : n ≤ 12) : Copied start (execute (List.replicate n copyWord).flatten start) n :=
    copy_prefix start (limit := 12) startLive (by rw [output]; exact outValid) (by rw [input]; exact inputValid)
      (by rw [input,output]; exact .inr (fun p hit => c.outputAffine p ⟨outInside p hit.1,hit.2⟩)) n fits
  have grants (n : Nat) (fits : n ≤ 12) :
      DataGrants c.authority (List.replicate n copyWord).flatten start := by
    induction n with
    | zero => trivial
    | succ n ih =>
      have effect := setupCopy n (by omega)
      simp only [List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,data_grants_append]
      refine ⟨ih (by omega),word_grants _ _ effect.live ?_ ?_⟩
      · intro i within
        rw [effect.source,input,BitVec.add_assoc,← BitVec.ofNat_add]
        exact c.readSource true _ (caller_region_contains_offset _ inputValid _ (by change _ < 96; omega))
      · intro i within
        rw [effect.target,output,BitVec.add_assoc,← BitVec.ofNat_add]
        exact c.writeOutput _ (outInside _ (caller_region_contains_offset _ outValid _ (by change _ < 96; omega)))
  have allowed : DataGrants c.authority affineCopy s := by
    rw [affineCopy,data_grants_append]
    exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,grants 12 (by decide)⟩
  have endCopy := setupCopy 12 (by decide)
  have done : affineCopied s = execute (List.replicate 12 copyWord).flatten start := by
    unfold affineCopied affineCopy
    rw [execute_append]
    rfl
  have mem : byteView (affineCopied s).mem =
      copyWords (byteView s.mem) (layout c.cpu).destination ((layout c.cpu).second) 12 := by
    rw [done,endCopy.memory,output,input,show start.mem = s.mem by change (affineCopyStart s).mem = _; rw [setup]]
  have live : (affineCopied s).ms = none := by rw [done]; exact endCopy.live
  obtain ⟨_,run,_,rfl⟩ := wrapper_replay affine_copy_code ready.pc (ready.placed.images .wrapper)
    (c.codeRights .wrapper) allowed live
  refine ⟨run,⟨?_,?_,live,?_,?_,?_⟩⟩
  · rw [done,endCopy.pc,show start.rip = s.rip+7#64 from congrArg Cpu.rip setup,ready.pc]
    bv_omega
  · rw [done,endCopy.stack,startSp]
  · rw [done,endCopy.dstSaved,show start.regs.get .rbx = s.regs.get .rbx by
      change (affineCopyStart s).regs.get .rbx = _
      rw [setup]
      simp (config := {decide := true}) [Regs.get_set_ne]]
    exact ready.output
  · exact mem
  · intro p away
    rw [← byteView_read (affineCopied s).mem p,mem]
    exact (read8_of_cell p (writeWords_outside _ _ _ _ p (caller_outside_delta _ outValid p away))).trans
      (byteView_read s.mem p)

end Crypto.BlsG1AddAffine.X86_64.ADX
