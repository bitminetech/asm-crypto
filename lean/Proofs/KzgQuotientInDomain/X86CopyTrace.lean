import Proofs.KzgBatchInverse.X86Rights
import Proofs.KzgQuotientInDomain.X86Fill

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord WriteWord word_grant)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses data_grants_append execute_append loadWord saveWord load_word_effect)

theorem trace_cat (a b : List Instr) (s : Cpu) :
    parentTrace (a ++ b) s = parentTrace a s ++ parentTrace b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, parentTrace, execute, List.foldl_cons, ih]

structure SameCopy (s t : Cpu) : Prop where
  ls : s.ms = none
  lt : t.ms = none
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  out : s.regs.get .rbx = t.regs.get .rbx

variable {s t : Cpu}

theorem SameCopy.advance (h : SameCopy s t) (off : Val) (len : Nat) :
    SameCopy (execute (pair off len) s) (execute (pair off len) t) := by
  rw [pair_effect _ _ _ h.ls,pair_effect _ _ _ h.lt]
  exact ⟨h.ls,h.lt,by simp [moved,h.pc],h.sp,h.out⟩

theorem SameCopy.word (h : SameCopy s t) (off : Val) (len : Nat) :
    parentTrace (pair off len) s = parentTrace (pair off len) t := by
  have out := h.out
  have sp := h.sp
  have pc := h.pc
  simp only [pair,parentTrace,observes_eq] <;>
    rw [load_word_effect _ _ _ _ _ h.ls,load_word_effect _ _ _ _ _ h.lt] <;>
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,loadWord,saveWord,
      Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,sp,pc,out]

theorem SameCopy.block (h : SameCopy s t) :
    parentTrace copy s = parentTrace copy t := by
  have b := h.advance 0 3
  have c := b.advance 8 4
  have d := c.advance 16 4
  simp only [copy_pairs,trace_cat,execute_append]
  rw [h.word,b.word,c.word,d.word]

theorem block_length (s : Cpu) : (parentTrace copy s).length = 8 := by
  rw [copy_pairs];rfl

theorem word_grants (s : Cpu) (off : Val) (len : Nat) (a : Authority)
    (live : s.ms = none)
    (r : ReadWord a (s.regs.get .rsp + 40#64 + off))
    (w : WriteWord a (s.regs.get .rbx + off)) :
    DataGrants a (pair off len) s := by
  let p := s.regs.get .rsp + 40#64 + off
  let q := s.regs.get .rbx + off
  refine ⟨⟨[⟨false,p,8⟩],?_,word_grant a false p r⟩,
    ⟨[⟨true,q,8⟩],?_,word_grant a true q w⟩,trivial⟩
  all_goals
    try rw [load_word_effect _ _ _ _ _ live]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,p,q,
      loadWord,saveWord,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,BitVec.add_assoc]

theorem block_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (r : ∀ j < 4, ReadWord a (s.regs.get .rsp + 40#64 + BitVec.ofNat 64 (8*j)))
    (w : ∀ j < 4, WriteWord a (s.regs.get .rbx + BitVec.ofNat 64 (8*j))) :
    DataGrants a copy s := by
  simp only [copy_pairs,data_grants_append,execute_append]
  rw [pair_effect _ 0 _ live,pair_effect _ 8 _ (by exact live),
    pair_effect _ 16 _ (by exact live)]
  exact ⟨⟨⟨word_grants _ _ _ a live (r 0 (by decide)) (w 0 (by decide)),
    word_grants _ _ _ a live (r 1 (by decide)) (w 1 (by decide))⟩,
    word_grants _ _ _ a live (r 2 (by decide)) (w 2 (by decide))⟩,
    word_grants _ _ _ a live (r 3 (by decide)) (w 3 (by decide))⟩


end Crypto.Kzg.QuotientInDomain.X86_64
