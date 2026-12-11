import Proofs.SHA512Update.X86Result
import Proofs.SHA512Update.X86Ambient


namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment byteView byteView_read platformState savedReg)
open Crypto.SHA512Blocks.X86_64.Caller (LinkedSchedule Routine)
open Crypto.SHA512Update.ARM64 (readInput StateMatches read_chain_word)
open Crypto.Reference.SHA512Update (updateByteList ethLibChain)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20 (readBytes)

structure CallerABI (entry out : Cpu) : Prop where
  pc : out.rip = entry.mem.readSize .q (entry.regs.get .rsp)
  stack : out.regs.get .rsp = entry.regs.get .rsp + 8#64
  status : out.regs.get .rax = 0#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = entry.regs.get (savedReg i)
  platform : platformState out = platformState entry

theorem readInput_matches {s : Cpu} (valid : (contextRegion s).Valid) {a b : Mem}
    (cells : ∀ p, (contextRegion s).Contains p → a.read p = b.read p) :
    StateMatches (byteView a) (s.regs.get .rdi) (readInput (byteView b) (s.regs.get .rdi)) := by
  let ctx := s.regs.get .rdi
  have byte (i : Nat) (fit : i < 200) :
      a.read (ctx + BitVec.ofNat 64 i) = b.read (ctx + BitVec.ofNat 64 i) :=
    cells _ (caller_region_contains_offset _ valid i fit)
  have words : (readInput (byteView a) ctx).chain = (readInput (byteView b) ctx).chain := by
    apply Crypto.Reference.SHA512Digest.stateWords_injective
    apply Vector.ext
    intro i hi
    let word : Fin 8 := ⟨i, hi⟩
    change (readInput (byteView a) ctx).chain.words.get word = (readInput (byteView b) ctx).chain.words.get word
    rw [read_chain_word, read_chain_word, ← Crypto.X86_64.byteView_read64, ← Crypto.X86_64.byteView_read64]
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact byte _ (by have := word.isLt; omega)
  have count : (readInput (byteView a) ctx).count = (readInput (byteView b) ctx).count := by
    change (byteView a).read64 (ctx + 64#64) = (byteView b).read64 (ctx + 64#64)
    rw [← Crypto.X86_64.byteView_read64, ← Crypto.X86_64.byteView_read64]
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    exact byte _ (by omega)
  have tail : (readInput (byteView a) ctx).tail.toArray = (readInput (byteView b) ctx).tail.toArray := by
    apply Array.ext
    · rw [Vector.size_toArray, Vector.size_toArray]
      exact congrArg (fun n : Val => n.toNat % 128) count
    · intro i ha hb
      have short : i < 128 := by rw [Vector.size_toArray] at ha; omega
      apply UInt8.toBitVec_inj.mp
      change ((readBytes (byteView a) (ctx + 72#64) ((readInput (byteView a) ctx).count.toNat % 128)).toArray[i]'ha).toBitVec =
        ((readBytes (byteView b) (ctx + 72#64) ((readInput (byteView b) ctx).count.toNat % 128)).toArray[i]'hb).toBitVec
      simp only [readBytes, Vector.toArray_ofFn, Array.getElem_ofFn, UInt8.toBitVec_ofBitVec, byteView_read]
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
      exact byte _ (by omega)
  exact ⟨words, count, tail⟩

private theorem CallerMemory.fetch_scope {base rights s message extent}
    (caller : CallerMemory base rights s message extent) (r : UpdateRoutine) (j : Nat)
    (fit : j < r.routine.width) :
    (updateScope base s extent).protected (r.routine.address (base - 176#64) + BitVec.ofNat 64 j) := by
  apply Or.inl
  apply Or.inr
  apply Or.inr
  cases r with
  | update =>
    have width : (Routine.update).width = 305 := by decide +kernel
    change j < (Routine.update).width at fit
    rw [width] at fit
    have shift : (Routine.update).address (base - 176#64) = base := by
      change base - 176#64 + 176#64 = base
      bv_omega
    change (codeRegion base).Contains ((Routine.update).address (base - 176#64) + BitVec.ofNat 64 j)
    rw [shift]
    exact caller_region_contains_offset _ caller.codeValid j (by change j < 2384; omega)
  | blocks =>
    have width : (Routine.blocks).width = 1135 := by decide +kernel
    change j < (Routine.blocks).width at fit
    rw [width] at fit
    have shift : (Routine.blocks).address (base - 176#64) = base + 608#64 := by
      change base - 176#64 + 784#64 = base + 608#64
      bv_omega
    change (codeRegion base).Contains ((Routine.blocks).address (base - 176#64) + BitVec.ofNat 64 j)
    rw [shift, BitVec.add_assoc, ← show BitVec.ofNat 64 608 = 608#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ caller.codeValid (608 + j) (by change 608 + j < 2384; omega)

theorem CallerMemory.transport_result {base rights s message extent stage out events}
    (caller : CallerMemory base rights s message extent)
    (path : UpdateReplay (base - 176#64) rights s events out)
    (abi : ReturnResult s stage out)
    (fit : (readInput (byteView s.mem) (s.regs.get .rdi)).count.toNat + message.bytes.size < 2^64)
    (result : StateMatches (byteView out.mem) (s.regs.get .rdi)
      (updateByteList (readInput (byteView s.mem) (s.regs.get .rdi)) message fit).2)
    (ethereum : (readInput (byteView out.mem) (s.regs.get .rdi)).chain =
      ethLibChain (readInput (byteView s.mem) (s.regs.get .rdi)) message.bytes.data)
    (env : Environment (updateScope base s extent)) (tick : Nat) (actual : Mem)
    (held : KeepsBorrowed (updateScope base s extent) s.mem.read actual.read) :
    let scope := updateScope base s extent
    let ctx := s.regs.get .rdi
    let input := readInput (byteView s.mem) ctx
    ∃ final, LinkedSchedule (base - 176#64) rights env tick {s with mem := actual} events final ∧
      CallerABI {s with mem := actual} final ∧ StateMatches (byteView final.mem) ctx (updateByteList input message fit).2 ∧
      (readInput (byteView final.mem) ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, scope.shared p → ¬ scope.exclusive p → final.mem.read p = actual.read p) := by
  dsimp only
  obtain ⟨memory, run, cells, frame⟩ := native_schedule path caller.scopeRights caller.fetch_scope env tick actual held
  let final : Cpu := {out with mem := memory}
  refine ⟨final, run, ?_, ?_, ?_, frame⟩
  · have savedLink : s.mem.readSize .q (s.regs.get .rsp) = actual.readSize .q (s.regs.get .rsp) := by
      apply Mem.readN_congr _ _ _ 8
      intro j hj
      exact (held _ (.inl (.inr (.inl (caller_region_contains_offset _ caller.linkValid j hj))))).symm
    exact ⟨abi.pc.trans savedLink, abi.stack, abi.status, abi.live, abi.saved, path.linked.platform⟩
  · have copy : StateMatches (byteView memory) (s.regs.get .rdi)
        (readInput (byteView out.mem) (s.regs.get .rdi)) :=
      readInput_matches caller.contextValid (fun p h => cells p (.inr (.inl h)))
    exact ⟨copy.chain.trans result.chain, copy.count.trans result.count, copy.tail.trans result.tail⟩
  · have copy : StateMatches (byteView memory) (s.regs.get .rdi)
        (readInput (byteView out.mem) (s.regs.get .rdi)) :=
      readInput_matches caller.contextValid (fun p h => cells p (.inr (.inl h)))
    exact copy.chain.trans ethereum

theorem CallerMemory.scheduled_result {base rights s message extent}
    (caller : CallerMemory base rights s message extent)
    (fit : (readInput (byteView s.mem) (s.regs.get .rdi)).count.toNat + message.bytes.size < 2^64)
    (env : Environment (updateScope base s extent)) (tick : Nat) (actual : Mem)
    (held : KeepsBorrowed (updateScope base s extent) s.mem.read actual.read) :
    let scope := updateScope base s extent
    let ctx := s.regs.get .rdi
    let input := readInput (byteView s.mem) ctx
    ∃ events final, LinkedSchedule (base - 176#64) rights env tick {s with mem := actual} events final ∧
      CallerABI {s with mem := actual} final ∧ StateMatches (byteView final.mem) ctx (updateByteList input message fit).2 ∧
      (readInput (byteView final.mem) ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, scope.shared p → ¬ scope.exclusive p → final.mem.read p = actual.read p) := by
  obtain ⟨stage, out, ⟨events, trace⟩, abi, state, ethereum, _⟩ := caller.serial_result fit
  exact ⟨events, caller.transport_result trace abi fit state ethereum env tick actual held⟩

end Crypto.SHA512Update.X86_64
