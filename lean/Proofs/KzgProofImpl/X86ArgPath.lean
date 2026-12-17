import Proofs.KzgProofImpl.X86Stage
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)
open Crypto.Poly1305.X86_64 (move move_effect storeImmediate data_grants_append)
open Crypto.Kzg.Challenge.X86_64 (lea_q store_reg_q)
open Crypto.X86_64 (DataByte)
open Crypto.Kzg.BlobToKzgCommitment.X86_64 (shifted multiply headers)

theorem before_store (s : Cpu) (live : s.ms = none) :
    (execute (hitArgsOps.take 7) s).regs.get .rcx = s.regs.get .r13 + 655360#64 := by
  rw [show hitArgsOps.take 7 = hitArgsOps.take 4 ++ [move .rsi .rbp,move .rdx .r15,
    ⟨.lea .q .rcx {base := some .r13,disp := 655360},7⟩] by rfl]
  have fullMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [hitArgsOps,List.take,List.cons_append,List.nil_append,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl,
    step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
    step_lea .q .r8 _ (by exact live) rfl,step_lea .q .rdi _ (by exact live) rfl,
    move_effect _ .rsi .rbp (by exact live),move_effect _ .rdx .r15 (by exact live),
    lea_q _ .rcx .r13 _ _ (by exact live)]
  simp (config := {decide := true}) [index,counter,Cpu.getReg,Cpu.readMem,Flags.shiftCount,Value.writeView,
    Value.trunc,Size.mask,fullMask,live,BitVec.add_assoc,Ea.offset,Scale.toVal,Regs.get_set_ne,fromReg,Ea.addr]
  all_goals rfl


theorem before_arena (s : Cpu) (live : s.ms = none) (n : s.regs.get .rcx = 4096#64) :
    (execute (headers.take 3) s).regs.get .r8 = s.regs.get .r8 := by
  let u : Cpu := {s with mem := s.mem.writeSize .q (s.regs.get .r8) 4096#64, rip := s.rip + 3#64}
  have first : step ⟨.mov .q (.mem {base := some .r8}) (.reg .rcx),3⟩ s = u := by
    rw [store_reg_q s .r8 .rcx 0 3 live,n,show s.regs.get .r8 + 0 = s.regs.get .r8 from BitVec.add_zero _]
  let v := step ⟨.bin .add .q (.reg .rcx) (.imm 37160),7⟩ (step multiply u)
  obtain ⟨regs,pc,mem,ok⟩ := shifted u live
  have mid : v.regs = s.regs.set .rcx 168232#64 ∧ v.mem = u.mem ∧
      v.rip = s.rip + 14#64 ∧ v.ms = none := by
    unfold v
    rw [step_add_operand _ _ _ _ ok rfl]
    simp only [Cpu.readOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,regs,pc,mem,ok,BitVec.add_assoc]
    simp (config := {decide := true}) [u,Regs.set_set_same,Regs.get_set_ne,
      Poly1305.addWord,n,live,BitVec.add_assoc]
    all_goals rfl
  have fin : v.regs.get .r8 = s.regs.get .r8 := by
    rw [mid.1];simp [Regs.get_set_ne]
  simp only [headers,List.take,execute,List.foldl_cons,List.foldl_nil]
  rw [first]
  exact fin

private theorem header_ok (adx : Bool) : checkFragment adx 48 header = true := by cases adx <;> decide +kernel

theorem Running.header_path (h : Running c s) (init : Initialized c.entry s) (p : s.rip = c.base + 48#64) :
    c.Path s (parentTrace header s) (execute header s) := by
  have a := h.active.ready
  have b := h.header_stage init p
  refine Walk.main (fragment_replay (header_ok c.adx) p a.code a.rights ?_ b.live)
  have cap : WriteWord c.auth (s.regs.get .rdx) := by rw [show s.regs.get .rdx = c.req.length.base from init.third];exact h.grant_length
  rw [show header = [storeImmediate .rdx 0 393216 7] by decide +kernel]
  exact ⟨⟨[⟨true,s.regs.get .rdx,8⟩],by simp [storeImmediate,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes],BatchInverse.X86_64.word_grant _ true _ cap⟩,trivial⟩

theorem Running.domainArgs_path (h : Running c s) (p : s.rip = c.base + 60#64) :
    c.Path s (parentTrace domainArgs s) (execute domainArgs s) := by
  have a := h.active.ready
  have b := h.domainArgs_stage p
  refine Walk.main (fragment_replay ((fragments c.adx).domainArgsOK) p a.code a.rights ?_ b.live)
  rw [domainArgs_bytes];exact ⟨⟨[],rfl,by simp⟩,trivial⟩

theorem Running.hitArgs_path (h : Running c s) (p : s.rip = c.base + 242#64) :
    c.Path s (parentTrace hitArgs s) (execute hitArgs s) := by
  have a := h.active.ready
  have b := h.hitArgs_stage p
  refine Walk.main (fragment_replay ((fragments c.adx).hitArgsOK) p a.code a.rights ?_ b.live)
  have read : ∀ p, DataByte ⟨false,s.regs.get .rsp + 0#64,8⟩ p →
      canonical p = true ∧ c.auth.readable p := by
    rw [h.regs.stack]
    rintro _ ⟨j,hj,rfl⟩
    have z := space a.layout
    apply a.read _ ∘ Or.inr
    apply z.inside
    rw [cell_eq]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ (cell_eq _ ▸ z.valid) j hj
  rw [hitArgs_bytes,← List.take_append_drop 7 hitArgsOps,data_grants_append]
  refine ⟨⟨⟨[⟨false,s.regs.get .rsp + 0#64,8⟩],by simp [storeImmediate,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes],by simpa using read⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,?_⟩
  have cap : WriteWord c.auth ((execute (hitArgsOps.take 7) s).regs.get .rcx) := by
    rw [before_store _ h.live,h.regs.work];exact h.grant_length
  refine ⟨⟨[⟨true,(execute (hitArgsOps.take 7) s).regs.get .rcx,8⟩],?_,BatchInverse.X86_64.word_grant _ true _ cap⟩,trivial⟩
  change Crypto.Poly1305.X86_64.localAccesses _ (storeImmediate .rcx 0 393216 7) = _
  simp [storeImmediate,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes]

theorem Running.linearArgs_path (h : Running c s) (p : s.rip = c.base + 351#64) :
    c.Path s (parentTrace linearArgs s) (execute linearArgs s) := by
  have a := h.active.ready
  have b := h.linearArgs_stage p
  refine Walk.main (fragment_replay ((fragments c.adx).linearArgsOK) p a.code a.rights ?_ b.live)
  rw [linear_split,data_grants_append,data_grants_append,allocate_effect s h.live]
  refine ⟨⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,?_⟩,⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩⟩
  have ptr : (allocated s).regs.get .r8 = s.regs.get .r13 + 655360#64 := by simp [allocated]
  have cap : WriteWord c.auth ((allocated s).regs.get .r8) := by rw [ptr,h.regs.work];exact h.grant_length
  have more : WriteWord c.auth ((execute (headers.take 3) (allocated s)).regs.get .r8 + 8#64) := by
    rw [before_arena (allocated s) (by simp only [allocated,h.live]) (by simp (config := {decide := true}) [allocated,Regs.get_set_ne]),ptr,h.regs.work,BitVec.add_assoc]
    exact h.grant_arena
  rw [← List.take_append_drop 3 headers,data_grants_append]
  refine ⟨⟨⟨[⟨true,(allocated s).regs.get .r8,8⟩],?_,BatchInverse.X86_64.word_grant _ true _ cap⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,
    ⟨⟨[⟨true,(execute (headers.take 3) (allocated s)).regs.get .r8 + 8#64,8⟩],?_,BatchInverse.X86_64.word_grant _ true _ more⟩,trivial⟩⟩
  all_goals simp [headers,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes]

end Crypto.Kzg.ProofImpl.X86_64
