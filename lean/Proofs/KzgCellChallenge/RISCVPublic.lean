import Proofs.KzgCellChallenge.RISCVPublicLocal
import Proofs.KzgCellChallenge.RISCVPreparePath

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_zero)
open Crypto.Poly1305.RISCV64 (Op PublicFlow publicPath public_path observations execute)

structure SamePublic {image : Image} {base : Addr} (a b : Invocation image base) : Prop where
  result : a.cpu.reg 10#5 = b.cpu.reg 10#5
  request : a.request.base = b.request.base
  work : a.cpu.reg 12#5 = b.cpu.reg 12#5
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5
  commitments : a.args.commitments.size = b.args.commitments.size
  entries : a.args.entries.size = b.args.entries.size
  table : a.request.table = b.request.table
  commitmentIndices : a.request.commitmentIndices = b.request.commitmentIndices
  cellIndices : a.request.cellIndices = b.request.cellIndices
  cells : a.request.cells = b.request.cells
  proofs : a.request.proofs = b.request.proofs
  pointers : a.request.pointers.toList = b.request.pointers.toList

theorem common_dst {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) (i : Nat) : commitmentDest a i = commitmentDest b i := by
  simp only [commitmentDest, same.work]

theorem common_record {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) (i : Nat) : recordDest a i = recordDest b i := by
  simp only [recordDest, recordOffset, same.work, same.commitments]

theorem common_pointers {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) (i : Nat) (ai : i < a.args.commitments.size) (bi : i < b.args.commitments.size) :
    (commitmentSource (c := a) ⟨i, ai⟩).base = (commitmentSource (c := b) ⟨i, bi⟩).base := by
  change a.request.pointers[i] = b.request.pointers[i]
  have pa : i < a.request.pointers.toList.length := by simpa using ai
  have pb : i < b.request.pointers.toList.length := by simpa using bi
  have h : a.request.pointers.toList[i]'pa = b.request.pointers.toList[i]'pb := by
    have eq := congrArg (fun l : List Addr => l[i]?) same.pointers
    have ah := getElem?_pos a.request.pointers.toList i pa
    have bh := getElem?_pos b.request.pointers.toList i pb
    change a.request.pointers.toList[i]? = b.request.pointers.toList[i]? at eq
    rw [ah, bh] at eq
    exact Option.some.inj eq
  simpa using h

theorem common_index_array {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) (cell : Bool) :
    (arrayRegion a.request cell).base = (arrayRegion b.request cell).base := by
  cases cell
  · exact same.commitmentIndices
  · exact same.cellIndices

theorem common_payload {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) (proof : Bool) :
    (payloadRegion a.request proof).base = (payloadRegion b.request proof).base := by
  cases proof
  · exact same.cells
  · exact same.proofs

private theorem count_arg_public {s t : CPU} (pc : s.pc = t.pc)
    (src : s.reg 11#5 = t.reg 11#5) : observations arguments s = observations arguments t := by
  have cert : (publicPath arguments [0#5,11#5]).isSome = true := by decide +kernel
  apply public_observations cert pc
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact (reg_zero s).trans (reg_zero t).symm
  · exact src

private theorem length_public {s t : CPU} (pc : s.pc = t.pc) :
    observations lengths s = observations lengths t := by
  have cert : (publicPath lengths []).isSome = true := by decide +kernel
  exact public_observations cert pc (fun _ hi => (List.not_mem_nil hi).elim)

private theorem metadata_public {s t : CPU} (pc : s.pc = t.pc) (work : s.reg 19#5 = t.reg 19#5) :
    observations stores s = observations stores t := by
  have cert : (publicPath stores [19#5]).isSome = true := by decide +kernel
  exact public_observations cert pc (fun _ hi => by obtain rfl := List.mem_singleton.mp hi; exact work)

private theorem domain_public {s t : CPU} (pc : s.pc = t.pc) (work : s.reg 19#5 = t.reg 19#5) :
    observations domainCode s = observations domainCode t := by
  let preOps := domainCode.take 2
  let suffix := domainCode.drop 2
  have bytes : domainCode = preOps ++ suffix := rfl
  have cert1 : (publicPath preOps []).isSome = true := by decide +kernel
  have cert2 : (publicPath suffix [6#5,19#5]).isSome = true := by decide +kernel
  have effect (s : CPU) : (execute preOps s).pc = s.pc + 8#64 ∧
      (execute preOps s).reg 6#5 = domainPtr s ∧ (execute preOps s).reg 19#5 = s.reg 19#5 := by
    change (execute (domainCode.take 2) s).pc = _ ∧ _ ∧ _
    rw [domain_pointer]
    simp (config := {decide := true}) [pointerStage, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have pointers : (execute preOps s).reg 6#5 = (execute preOps t).reg 6#5 := by
    rw [(effect s).2.1, (effect t).2.1, domainPtr, domainPtr, pc]
  have works : (execute preOps s).reg 19#5 = (execute preOps t).reg 19#5 :=
    (effect s).2.2.trans (work.trans (effect t).2.2.symm)
  have suf := public_observations cert2 ((effect s).1.trans ((congrArg (· + 8#64) pc).trans (effect t).1.symm))
    (by
      intro r found
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl
      · exact pointers
      · exact works)
  rw [bytes, observed_append, observed_append,
    public_observations cert1 pc (fun _ hi => (List.not_mem_nil hi).elim), suf]

theorem seeded_public {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) :
    observations prepareOps a.cpu = observations prepareOps b.cpu := by
  have basePC := a.pc.trans b.pc.symm
  have framePC : (framed a.cpu).pc = (framed b.cpu).pc := by
    simp only [framed, Crypto.HMACSHA256.RISCV64.enteredFrame_pc, basePC]
  have frameReq : (framed a.cpu).reg 11#5 = (framed b.cpu).reg 11#5 := by
    simp only [framed, Crypto.HMACSHA256.RISCV64.enteredFrame_reg _ _ _ (by decide : (11#5 : Reg) ≠ 2#5)]
    rw [a.requestAddress, b.requestAddress, same.request]
  have countPC (s : CPU) : (countLoaded s).pc = (framed s).pc + 14#64 := by
    rw [countLoaded, arguments_effect]; rfl
  have lenPC (s : CPU) : (sized s).pc = (countLoaded s).pc + 24#64 := by
    rw [sized, lengths_effect]; rfl
  have alike : (countLoaded a.cpu).pc = (countLoaded b.cpu).pc := by rw [countPC, countPC, framePC]
  have sizedPC : (sized a.cpu).pc = (sized b.cpu).pc := by rw [lenPC, lenPC, alike]
  have atMeta := (metadata_pc a).trans (metadata_pc b).symm
  have atDomain := (fixed_domain_pc a).trans (fixed_domain_pc b).symm
  have gpA := fixed_domain_args a
  have gpB := fixed_domain_args b
  have mA : CountState a (countDomain a.cpu) := count_store_args gpA false
  have mB : CountState b (countDomain b.cpu) := count_store_args gpB false
  have nA : CountState a (doneDomain a.cpu) := count_store_args mA true
  have nB : CountState b (doneDomain b.cpu) := count_store_args mB true
  have atM : (countDomain a.cpu).pc = (countDomain b.cpu).pc := by
    rw [countDomain, countDomain, endian_effect, endian_effect]
    change (firstDomain a.cpu).pc + 64#64 = (firstDomain b.cpu).pc + 64#64
    rw [atDomain]
  have atN : (doneDomain a.cpu).pc = (doneDomain b.cpu).pc := by
    rw [doneDomain, doneDomain, endian_effect, endian_effect]
    change (countDomain a.cpu).pc + 64#64 = (countDomain b.cpu).pc + 64#64
    rw [atM]
  have final : observations seedCode (doneDomain a.cpu) = observations seedCode (doneDomain b.cpu) := by
    have accepted : (publicPath seedCode []).isSome = true := by decide +kernel
    exact public_observations accepted atN (fun _ h => (List.not_mem_nil h).elim)
  unfold prepareOps preMetaOps domainOps
  simp only [observed_append, Crypto.Poly1305.RISCV64.execute_append]
  have frameRun (s : CPU) : execute frameCode s = framed s := frame_effect s
  simp only [frameRun]
  change observations frameCode a.cpu ++ observations arguments (framed a.cpu) ++
      observations lengths (countLoaded a.cpu) ++ observations stores (sized a.cpu) ++
      (observations domainCode (headerStart a.cpu) ++ observations (endianCode .commitments) (firstDomain a.cpu) ++
        observations (endianCode .cells) (countDomain a.cpu)) ++ observations seedCode (doneDomain a.cpu) =
    observations frameCode b.cpu ++ observations arguments (framed b.cpu) ++
      observations lengths (countLoaded b.cpu) ++ observations stores (sized b.cpu) ++
      (observations domainCode (headerStart b.cpu) ++ observations (endianCode .commitments) (firstDomain b.cpu) ++
        observations (endianCode .cells) (countDomain b.cpu)) ++ observations seedCode (doneDomain b.cpu)
  rw [prologue_public basePC same.stack, count_arg_public framePC frameReq, length_public alike,
    metadata_public sizedPC ((sized_arguments a).work.trans (same.work.trans (sized_arguments b).work.symm)),
    domain_public atMeta ((metadata_args a).work.trans (same.work.trans (metadata_args b).work.symm)),
    write_public .commitments atDomain (gpA.work.trans (same.work.trans gpB.work.symm)),
    write_public .cells atM (mA.work.trans (same.work.trans mB.work.symm)), final]

end Crypto.Kzg.CellChallenge.RISCV64
