import Proofs.BlsKeyCacheFill.X86StorePath

namespace Crypto.BlsKeyCacheFill.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (DataGrants localAccesses CodeAuthority data_grants_append execute_append)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord)
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parent_trace_append)
open Crypto.X86_64 (byteView)

variable {s : Cpu} {a : Authority} {base : Val}

open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

structure ComparisonAccess (a : Authority) (s : Cpu) : Prop where
  left : ∀ i : Fin 6, ReadWord a (s.regs.get .r15 + (BitVec.ofNat 64 (8 * i.val)+8#64))
  right : ∀ i : Fin 6, ReadWord a (s.regs.get .r14 + BitVec.ofNat 64 (8 * i.val))

theorem compare_grants (s : Cpu) (live : s.ms = none) (off : Val) (width : Nat)
    (left : ReadWord a (s.regs.get .r15 + (off + 8#64))) (right : ReadWord a (s.regs.get .r14 + off)) :
    DataGrants a (compareWord off width) s := by
  refine ⟨⟨[⟨false,s.regs.get .r15 + (off+8#64),8⟩],?_,word_grant _ false _ left⟩,
    ⟨[⟨false,s.regs.get .r14 + off,8⟩],?_,word_grant _ false _ right⟩,⟨[],rfl,by simp⟩,trivial⟩
  · simp [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,loadWord,fromReg,Ea.addr,Ea.offset,Size.bytes,BitVec.add_comm]
  · rw [load_word_effect _ _ _ _ _ live]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,
      Regs.get_set_ne,Size.bytes,BitVec.add_comm]

theorem Compared.grants {s t : Cpu} {acc p : Val} (h : Compared s t acc p)
    (rights : ComparisonAccess a s) (i : Fin 6) (width : Nat) :
    DataGrants a (compareWord (BitVec.ofNat 64 (8 * i.val)) width) t :=
  compare_grants _ h.live _ _ (by rw [h.entry];exact rights.left i) (by rw [h.key];exact rights.right i)

theorem comparison_grants (s : Cpu) (live : s.ms = none) (access : ComparisonAccess a s) :
    DataGrants a compareKey s := by
  have h0 := compare_initial s live
  have h1 := h0.stepWord 0 3
  have h2 := h1.stepWord 8 4
  have h3 := h2.stepWord 16 4
  have h4 := h3.stepWord 24 4
  have h5 := h4.stepWord 32 4
  have start : DataGrants a compareStart s := ⟨⟨[],rfl,by simp⟩,trivial⟩
  have last (t : Cpu) : DataGrants a compareEnd t := ⟨⟨[],rfl,by simp⟩,trivial⟩
  simp only [compare_bytes,data_grants_append,execute_append]
  exact ⟨⟨⟨⟨⟨⟨⟨start,h0.grants access 0 3⟩,h1.grants access 1 4⟩,h2.grants access 2 4⟩,
    h3.grants access 3 4⟩,h4.grants access 4 4⟩,h5.grants access 5 4⟩,last _⟩

theorem status_grants (s : Cpu) (read : ReadWord a (s.regs.get .r15)) :
    DataGrants a statusGate s := by
  refine ⟨⟨[⟨false,s.regs.get .r15,8⟩],?_,word_grant _ false _ read⟩,⟨[],rfl,by simp⟩,trivial⟩
  simp [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes]

theorem address_grants (s : Cpu) (live : s.ms = none)
    (stride : ReadWord a (s.regs.get .r12 + 8#64)) (off : ReadWord a (s.regs.get .r12 + 16#64)) :
    DataGrants a addresses s := by
  refine ⟨⟨[⟨false,s.regs.get .r12+8#64,8⟩],?_,word_grant _ false _ stride⟩,
    ⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,
    ⟨[⟨false,s.regs.get .r12+16#64,8⟩],?_,word_grant _ false _ off⟩,
    ⟨[],rfl,by simp⟩,trivial⟩
  · simp [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,loadWord,fromReg,Ea.addr,Ea.offset,Size.bytes,BitVec.add_comm]
  · rw [load_word_effect _ _ _ _ _ live,multiply _ .r14 .rbp (by exact live),
      add_register _ .r14 .rbx (by exact live),size_effect _ (by exact live),multiply _ .r15 .rbp (by exact live)]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,
      Regs.get_set_ne,Size.bytes,BitVec.add_comm]

end Crypto.BlsKeyCacheFill.X86_64
