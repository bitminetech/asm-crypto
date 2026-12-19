import Proofs.BlsEthFastAggregateVerify.X86EmptyReplay

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

namespace Crypto.BlsEthFastAggregateVerify.X86_64.Empty

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read byteView_read64)


open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.BlsXmd.X86_64 (Rows record)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (dataAccesses operandAccess)

def tailRows (p : Val) : Rows :=
  [[⟨false,p+1#64,1⟩],[⟨false,p+2#64,2⟩],[],[⟨false,p+4#64,4⟩],[],
   [⟨false,p+8#64,8⟩],
   [⟨false,p+16#64,8⟩],
   [⟨false,p+24#64,8⟩],
   [⟨false,p+32#64,8⟩],
   [⟨false,p+40#64,8⟩],
   [⟨false,p+48#64,8⟩],
   [⟨false,p+56#64,8⟩],
   [⟨false,p+64#64,8⟩],
   [⟨false,p+72#64,8⟩],
   [⟨false,p+80#64,8⟩],
   [⟨false,p+88#64,8⟩]]

theorem tail_log (s : Cpu) (live : s.ms = none) :
    observations tailScan s = record s.rip tailScan (tailRows (s.regs.get .rdx)) := by
  simp only [tailScan, firstBytes, observations, record, tailRows,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  rw [step_movx_memsrc .zero .d .b .rax _ live rfl]
  rw [step_movx_memsrc .zero .d .w .rcx _ (by exact live) rfl]
  simp (disch := exact live) only [or_reg_effect,load_word_effect,or_mem_effect]
  simp (config := {decide := true}) [foldWord,Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,fromReg,Size.bytes,Regs.get_set_ne]

theorem header_log (s : Cpu) (live : s.ms = none) :
    observations header s = record s.rip header [[⟨false,s.regs.get .rdx,1⟩],[]] := by
  simp only [header,observations,record]
  rw [step_cmp_mem_imm _ _ _ live rfl]
  simp [Crypto.BlsFpNeg.X86_64.localAccesses,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes]

theorem test_log (s : Cpu) : observations testTail s = record s.rip testTail [[]] := rfl

theorem publish_log (s : Cpu) (live : s.ms = none) :
    observations publish s = record s.rip publish [[],[],[⟨true,s.regs.get .r8,8⟩]] := by
  simp only [publish,observations,record]
  rw [step_setcc_reg .e .rax live,step_movx .zero .d .b .rax .rax (by exact live)]
  simp [Crypto.BlsFpNeg.X86_64.localAccesses,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,
    Regs.get_set_ne]

#print axioms tail_log
#print axioms header_log
#print axioms test_log
#print axioms publish_log

end Crypto.BlsEthFastAggregateVerify.X86_64.Empty
