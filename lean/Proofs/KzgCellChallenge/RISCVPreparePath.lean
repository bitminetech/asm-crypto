import Proofs.KzgCellChallenge.RISCVPreparedWords
import Proofs.KzgCellChallenge.RISCVCommitLoop

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute Replay DataGrants loaded CodeGrants fragment_replay)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_pc enteredFrame_reg)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def preMetaOps : List Op := frameCode ++ arguments ++ lengths ++ stores
def domainOps : List Op := domainCode ++ endianCode .commitments ++ endianCode .cells
def prepareOps : List Op := preMetaOps ++ domainOps ++ seedCode

attribute [local irreducible] Crypto.HMACSHA256.RISCV64.enteredFrame Crypto.HMACSHA256.ARM64.writeWords

theorem prepare_metadata {image : Image} {base : Addr} (c : Invocation image base) :
    ∃ seen, Replay image.chunks base c.cpu preMetaOps seen (headerStart c.cpu) := by
  let f := framed c.cpu
  let a := countLoaded c.cpu
  let b := sized c.cpu
  let d := headerStart c.cpu
  obtain ⟨seenF, pathF⟩ := frame_path c
  obtain ⟨codeF, execF⟩ := pathF.keeps_code c.wrapper c.wrapper_grants
  have request : f.reg 11#5 = c.request.base := (enteredFrame_reg _ _ _ (by decide)).trans c.requestAddress
  have fPC : f.pc = base + 28#64 := (enteredFrame_pc _ _).trans (by rw [c.pc])
  have exactMeta := metadata_decode image
  obtain ⟨seenA, pathA⟩ := fragment_replay exactMeta.1 fPC codeF execF
    (argument_rights (frame_view c) request)
  obtain ⟨codeA, execA⟩ := pathA.keeps_code codeF execF
  have argsPC (s : CPU) : (execute arguments s).pc = s.pc + 14#64 := by rw [arguments_effect]; rfl
  have aPC : a.pc = base + 42#64 := by
    rw [show a.pc = f.pc + 14#64 from argsPC f, fPC, BitVec.add_assoc]
    rfl
  have lenRights : DataGrants lengths a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  obtain ⟨seenB, pathB⟩ := fragment_replay exactMeta.2.1 aPC codeA execA lenRights
  obtain ⟨codeB, execB⟩ := pathB.keeps_code codeA execA
  have lenPC (s : CPU) : (execute lengths s).pc = s.pc + 24#64 := by rw [lengths_effect]; rfl
  have bPC : b.pc = base + 66#64 := by
    rw [show b.pc = a.pc + 24#64 from lenPC a, aPC, BitVec.add_assoc]
    rfl
  have bArgs := sized_arguments c
  obtain ⟨seenD, pathD⟩ := fragment_replay exactMeta.2.2 bPC codeB execB (metadata_rights bArgs.view bArgs.work)
  exact ⟨seenF ++ seenA ++ seenB ++ seenD, ((pathF.append pathA).append pathB).append pathD⟩

theorem prepare_domain {image : Image} {base : Addr} (c : Invocation image base)
    (codeD : loaded image.chunks base (headerStart c.cpu))
    (execD : CodeGrants image.chunks base (headerStart c.cpu)) :
    ∃ seen, Replay image.chunks base (headerStart c.cpu) domainOps seen (doneDomain c.cpu) := by
  let g := firstDomain c.cpu
  let m := countDomain c.cpu
  let n := doneDomain c.cpu
  have dArgs := metadata_args c
  obtain ⟨seenG, pathG⟩ := fragment_replay (prefix_decode image).1 (metadata_pc c) codeD execD
    (domain_rights dArgs.view dArgs.work (metadata_pc c))
  obtain ⟨codeG, execG⟩ := pathG.keeps_code codeD execD
  have gArgs := fixed_domain_args c
  obtain ⟨seenM, pathM⟩ := endian_execute_path .commitments (fixed_domain_pc c) codeG execG (count_rights gArgs false)
  obtain ⟨codeM, execM⟩ := pathM.keeps_code codeG execG
  have mPC : m.pc = base + 190#64 := by
    change (execute (endianCode .commitments) g).pc = _
    rw [endian_pc, fixed_domain_pc c, BitVec.add_assoc]
    rfl
  have mArgs : CountState c m := count_store_args gArgs false
  obtain ⟨seenN, pathN⟩ := endian_execute_path .cells mPC codeM execM (count_rights mArgs true)
  exact ⟨seenG ++ seenM ++ seenN, (pathG.append pathM).append pathN⟩

theorem prepare_seed {image : Image} {base : Addr} (c : Invocation image base)
    (codeN : loaded image.chunks base (doneDomain c.cpu))
    (execN : CodeGrants image.chunks base (doneDomain c.cpu)) :
    ∃ seen, Replay image.chunks base (doneDomain c.cpu) seedCode seen (seeded c.cpu) ∧
      CommitmentLoop c 0 (seeded c.cpu) := by
  let n := doneDomain c.cpu
  let z := seeded c.cpu
  let m := countDomain c.cpu
  have span (site : EndianSite) (s : CPU) : (endianState site s).pc = s.pc + 64#64 := rfl
  have mPC : m.pc = base + 190#64 := by
    change (execute (endianCode .commitments) (firstDomain c.cpu)).pc = _
    rw [endian_effect, span, fixed_domain_pc c, BitVec.add_assoc]
    rfl
  have nPC : n.pc = base + 254#64 := by
    change (execute (endianCode .cells) m).pc = _
    rw [endian_effect, span, mPC, BitVec.add_assoc]
    rfl
  have counts := count_store_args (count_store_args (fixed_domain_args c) false) true
  have nArgs : CountState c n := counts
  have seedRights : DataGrants seedCode n := ⟨rfl, rfl, trivial⟩
  obtain ⟨seenZ, pathZ⟩ := fragment_replay (prefix_decode image).2 nPC codeN execN seedRights
  have stable (r : Reg) (same : seedCode.all (fun i => !(i.target == some r)) = true) :
      z.reg r = n.reg r := execute_keeps_register seedCode n r same
  have seedMem (s : CPU) : (execute seedCode s).mem = s.mem := by rw [seed_effect]; rfl
  have seedPC (s : CPU) : (execute seedCode s).pc = s.pc + 6#64 := by rw [seed_effect]; rfl
  have atLoop : z.pc = base + 260#64 := by
    rw [show z.pc = n.pc + 6#64 from seedPC n, nPC, BitVec.add_assoc]
    rfl
  have cursor (s : CPU) : (execute seedCode s).reg 22#5 = s.reg 19#5 + 72#64 ∧
      (execute seedCode s).reg 23#5 = 0#64 := by
    rw [seed_effect]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  have atRow : z.reg 22#5 = commitmentDest c 0 := by
    rw [show z.reg 22#5 = _ from (cursor n).1, nArgs.work]
    rfl
  exact ⟨seenZ, pathZ, ⟨(seedMem n).symm ▸ nArgs.view, atLoop, (cursor n).2,
    (stable _ (by decide)).trans nArgs.commitments, (stable _ (by decide)).trans nArgs.entries,
    atRow, (stable _ (by decide)).trans nArgs.request, (stable _ (by decide)).trans nArgs.result,
    (stable _ (by decide)).trans nArgs.work, (stable _ (by decide)).trans nArgs.stack,
    fun _ no => (Nat.not_lt_zero _ no).elim⟩⟩


theorem prepare_path {image : Image} {base : Addr} (c : Invocation image base) :
    ∃ seen, Replay image.chunks base c.cpu prepareOps seen (seeded c.cpu) ∧ CommitmentLoop c 0 (seeded c.cpu) := by
  obtain ⟨metaObs, metaPath⟩ := prepare_metadata c
  obtain ⟨mc, me⟩ := metaPath.keeps_code c.wrapper c.wrapper_grants
  obtain ⟨domainObs, domain⟩ := prepare_domain c mc me
  obtain ⟨dc, de⟩ := domain.keeps_code mc me
  obtain ⟨seedObs, seed, state⟩ := prepare_seed c dc de
  exact ⟨metaObs ++ domainObs ++ seedObs, (metaPath.append domain).append seed, state⟩

end Crypto.Kzg.CellChallenge.RISCV64
