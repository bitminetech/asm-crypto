import Proofs.RISCV64.SailInstruction
import Proofs.RISCV64.CallCoverage

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions
open Crypto.ARM64.Imported (address_reconstruct)

set_option maxRecDepth 65536

noncomputable def runToReturn : Nat → SailM Bool
  | 0 => pure false
  | n+1 => do
    match ← stepScalar with
    | none => return false
    | some ast =>
      if scalarOp ast = some .ret then return true
      runToReturn n

private theorem imageDecoded {width : Nat} {ast : instruction} {i : Instruction}
    (p : shaInstruction (width,ast) = some i) : scalarOp ast = some i.op ∧ width = i.bytes := by
  cases h : scalarOp ast with
  | none => simp [shaInstruction, h] at p
  | some op =>
    have eq : (⟨op,width⟩ : Instruction) = i := Option.some.inj (by simpa [shaInstruction, h] using p)
    subst i
    exact ⟨rfl,rfl⟩

def fetchedBytes : FetchResult → Nat
  | .F_RVC _ => 2
  | .F_Base _ => 4
  | _ => 0

private theorem decodedWidth {bits : FetchResult} {m : Machine} {n : Nat} {r : DecodeResult}
    (result : decodeFetched m bits = some (n,r)) : fetchedBytes bits = n := by
  cases bits <;> simp only [decodeFetched, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at result
  all_goals exact result.1

theorem imageStep {base : Addr} {s : CPU} {i : Instruction} {m : Machine}
    (board : ScalarBoard m) (view : StateAgrees m s)
    (loaded : ImageLoaded base s.mem)
    (decoded : decodeAt (s.pc-base).toNat = some i)
    (source : SHAImageDecodeAt m (s.pc-base).toNat)
    (valid : validOperands i.op = true)
    (fetchPlace : FetchPlacement s.mem s.pc)
    (data : ∀ a ∈ i.op.accesses s, DataPlacement a)
    (allowed : (i.observations s).all (Access.permitted s.mem) = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ scalarOp ast = some i.op ∧
      fetchedBytes (instructionBits s.mem s.pc) = i.bytes ∧
      StateAgrees out (i.step s) ∧ SystemRegistersAgree m out := by
  obtain ⟨width, ast, legacy, parsed, projected, localDecoded⟩ := source
  rw [decoded] at localDecoded
  obtain rfl := Option.some.inj localDecoded
  obtain ⟨form,rfl⟩ := imageDecoded projected
  have exec := projected_retires (bytes := i.bytes) board view fetchPlace.1 valid form data
    (fun a ha => List.all_eq_true.mp allowed a (List.mem_cons_of_mem _ ha))
  obtain ⟨out,retired,agree,same⟩ := exec
  let off := (s.pc-base).toNat
  have bound : off + 4 ≤ image.size := by
    have limit := (decodeAt_range decoded).2
    have space : codeEnd + 4 ≤ image.size := by decide +kernel
    change off + i.bytes ≤ codeEnd at limit
    omega
  have atPC := address_reconstruct base s.pc
  have low := loaded_half base s.mem loaded off (by omega)
  have word := loaded_word base s.mem loaded off bound
  change base + BitVec.ofNat 64 off = s.pc at atPC
  rw [atPC] at low word
  have fetched := board.fetch (pc := s.pc) view.regs.pc view.ram fetchPlace
  have dec := decodeFetched_of_image (off := off) (read := fun n => image[n]!.toBitVec) low word parsed
  exact ⟨ast,out,stepScalar_of_fetch fetched dec board.compressed retired,form,decodedWidth dec,agree,same⟩

/-- Every step is fetched, decoded and retired by the upstream scalar
machine. Control-flow closure keeps every reached PC at a certified byte offset. -/
theorem run_image {base : Addr} {s out : CPU} {code : List Instruction}
    (path : ImageExecution base s code out) (perms : PermittedPath base s code)
    (hasReturn : ∃ i ∈ code, i.op = .ret)
    (imageInRAM : RAMWindow base image.size) (baseAligned : base.toNat % 8 = 0)
    (executable : s.mem.canExec base (codeEnd + 2) = true)
    (placed : ∀ a ∈ accessTrace code s, a.isData = true → DataPlacement a)
    (boundary : (s.pc-base).toNat ∈ shaStarts)
    (cert : ∀ m, DecodeProfile m → ∀ off ∈ shaStarts, SHAImageDecodeAt m off)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, (runToReturn code.length).run m = .ok true final ∧
      StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing m with
  | nil => simp at hasReturn
  | @cons s out i tail decoded last rest ih =>
    cases perms with
    | cons loaded allowed tailPerms =>
      have site := sha_site boundary decoded
      have fetchPlace := decoded_fetch_placement decoded imageInRAM baseAligned executable
      have data (a : Access) (ha : a ∈ i.op.accesses s) : DataPlacement a := by
        apply placed a (List.mem_append_left _ (List.mem_cons_of_mem _ ha))
        cases a with
        | read | write => rfl
        | fetch addr len =>
          rcases i with ⟨op, bytes⟩
          cases op <;> simp [Op.accesses] at ha
      obtain ⟨ast,after,step,form,_,agree,sys⟩ := imageStep board view loaded decoded
        (cert m board.decode _ boundary) site.1 fetchPlace data allowed
      simp only [List.length_cons, runToReturn, run_bind, run_map, step]
      by_cases returns : i.op = .ret
      · have endOfCall := last returns
        subst tail
        cases rest
        exact ⟨after,by simp [form, returns],agree,sys⟩
      · have nextStart := site.2 _ (step_offset returns)
        obtain ⟨a,ha,ra⟩ := hasReturn
        have tailRet : ∃ a ∈ tail, a.op = .ret :=
          ⟨a, (List.mem_cons.mp ha).resolve_left (fun h => returns (h ▸ ra)), ra⟩
        obtain ⟨final,ran,lastView,lastSys⟩ := ih tailPerms tailRet
          ((permitted_step_exec i s _ _).trans executable)
          (fun a ha => placed a (List.mem_append_right _ ha)) nextStart
          (board.of_system sys) agree
        exact ⟨final,by simpa [form, returns] using ran,lastView,sys.trans lastSys⟩

end Crypto.RISCV64.SailPort
