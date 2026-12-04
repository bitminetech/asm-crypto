import Models.RISCV64SailDecodePoly
import Proofs.RISCV64.SailInstruction
import Proofs.RISCV64.SailExtensions
import Proofs.HMACSHA256.RISCV64Program
import Proofs.Poly1305.RISCV64Replay

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 131072
set_option maxHeartbeats 4000000

/-- Local memory permissions and ordinary-RAM placement for the actual
observations of an instruction at the current PC. -/
structure OperandMemory (s : CPU) (events : List Access) : Prop where
  permitted : events.all (Access.permitted s.mem) = true
  placed : ∀ a ∈ events, a.isData = true → RAMWindow a.span.1 a.span.2

theorem OperandMemory.data {s : CPU} {events : List Access} (mem : OperandMemory s events)
    {a : Access} (member : a ∈ events) (kind : a.isData = true) : DataPlacement a := by
  have window := mem.placed a member kind
  have allowed := List.all_eq_true.mp mem.permitted a member
  cases a with
  | fetch => cases kind
  | read | write => exact ⟨window,beq_iff_eq.mp (Bool.and_eq_true_iff.mp allowed).1⟩

private theorem scalar_addi_valid {inst : instruction} {dst src : Reg} {imm : Addr}
    (decoded : scalar inst = some (.addi dst src imm)) : validOperands (.addi dst src imm) = true := by
  unfold scalar at decoded
  split at decoded <;> try cases decoded
  · simp [validOperands]
    bv_kernel
  · rename_i branch
    cases branch <;> cases decoded

private theorem scalarOp_addi_valid {inst : instruction} {dst src : Reg} {imm : Addr}
    (decoded : scalarOp inst = some (.addi dst src imm)) : validOperands (.addi dst src imm) = true := by
  unfold scalarOp at decoded
  split at decoded
  · cases decoded
    decide
  · split at decoded <;> exact scalar_addi_valid decoded

def validHmac : Crypto.HMACSHA256.RISCV64.Op → Bool
  | .scalar i =>
    match i.op with
    | .addi _ src imm =>
      validOperands i.op ||
        (i.bytes == 2 && src == 0 && (imm.extractLsb' 12 6 ++ 0#12).signExtend 64 == imm)
    | _ => validOperands i.op
  | .jal _ v => v.toNat % 2 == 0
  | _ => true

def validChaCha : Crypto.ChaCha20.RISCV64.Op → Bool
  | .core op => validHmac op
  | _ => true

def validPoly : Crypto.Poly1305.RISCV64.Op → Bool
  | .core op => validChaCha op
  | _ => true

theorem hmacOperand_retire {m : Machine} {s : CPU} {ast : instruction}
    {op : Crypto.HMACSHA256.RISCV64.Op} (board : ScalarBoard m) (view : StateAgrees m s)
    (even : s.pc.toNat % 2 = 0) (valid : validHmac op = true)
    (memory : OperandMemory s (op.accesses s))
    (projection : hmacInstruction (op.width,ast) = some op) :
    RetiresTo m op.width ast (op.step s) := by
  generalize width : op.width = bytes at projection ⊢
  unfold hmacInstruction at projection
  simp only at projection
  split at projection
  next y x d =>
    obtain rfl := Option.some.inj projection
    cases y; cases x; cases d; subst bytes
    exact hmac_sub_retires m s view _ _ _
  next imm d =>
    obtain rfl := Option.some.inj projection
    cases d; subst bytes
    exact hmac_lui_retires m s view _ _
  next imm d =>
    obtain rfl := Option.some.inj projection
    cases d; subst bytes
    exact hmac_jal_retires m s view _ _ _ board.misa (by decide) (evenAddress_add even (beq_iff_eq.mp valid))
  next =>
    obtain rfl := Option.some.inj projection
    subst bytes
    exact hmac_c_sub_retires m s view _ _
  next operands =>
    obtain ⟨imm,d⟩ := operands
    cases d
    change some (.scalar ⟨.addi _ 0 (((imm.signExtend 20) ++ 0#12).signExtend 64),bytes⟩) = some op at projection
    obtain rfl := Option.some.inj projection
    exact hmac_c_lui_retires_at_width m s view _ imm bytes
  next =>
    cases form : scalarOp ast with
    | none => simp [shaInstruction, form] at projection
    | some o =>
      have same : Crypto.HMACSHA256.RISCV64.Op.scalar ⟨o,bytes⟩ = op := by
        simpa [shaInstruction,form] using projection
      subst op
      have baseValid : validOperands o = true := by
        cases o with
        | addi => exact scalarOp_addi_valid form
        | _ => exact valid
      apply projected_retires board view even baseValid form
      · intro a h
        apply memory.data (List.mem_cons_of_mem _ h)
        cases a with
        | read | write => rfl
        | fetch => cases o <;> simp [Op.accesses] at h
      · exact fun a h => List.all_eq_true.mp memory.permitted a (List.mem_cons_of_mem _ h)

/-- A normalized ADDIW executes at the original width, including when Sail
returns it as a compressed redirection. -/
private theorem addiw_at_width {m : Machine} {s : CPU} (view : StateAgrees m s)
    {ast : instruction} {n : Nat} {raw : BitVec 12} {x d : regidx}
    (normal : (match expanded ast with | some (.ExecuteAs i) => i | _ => ast) = .ADDIW (raw,x,d)) :
    RetiresTo m n ast ((s.advance n).put (index d) (((s.reg (index x)).setWidth 32 + raw.signExtend 32).signExtend 64)) := by
  cases x with | Regidx x =>
    cases d with | Regidx d =>
      split at normal
      next inner expansion =>
        rw [normal] at expansion
        apply retireGpr_expanded_to m s view n ast (.ADDIW (raw,.Regidx x,.Regidx d)) d _
        · rw [executes_expanded expansion]; rfl
        · exact run_ADDIW _ s (view.regs.next _) d x raw
      next =>
        rw [normal]
        exact retireGpr_to m s view n _ d _ (run_ADDIW _ s (view.regs.next _) d x raw)

theorem chachaOperand_retire {m : Machine} {s : CPU} {ast : instruction}
    {op : Crypto.ChaCha20.RISCV64.Op} (board : ScalarBoard m) (view : StateAgrees m s)
    (even : s.pc.toNat % 2 = 0) (valid : validChaCha op = true)
    (memory : OperandMemory s (op.accesses s)) (p : chachaInstruction (op.width,ast) = some op) :
    RetiresTo m op.width ast (op.step s) := by
  generalize width : op.width = bytes at p ⊢
  unfold chachaInstruction at p
  simp only at p
  split at p
  next raw x d normal =>
    obtain rfl := Option.some.inj p
    exact addiw_at_width view normal
  next =>
    cases eq : hmacInstruction (bytes,ast) with
    | none => simp [eq] at p
    | some inner =>
      have same : Crypto.ChaCha20.RISCV64.Op.core inner = op := by simpa [eq] using p
      subst op
      subst bytes
      exact hmacOperand_retire board view even valid memory eq

theorem polyOperand_retire {m : Machine} {s : CPU} {ast : instruction}
    {op : Crypto.Poly1305.RISCV64.Op} (board : ScalarBoard m) (view : StateAgrees m s)
    (even : s.pc.toNat % 2 = 0) (valid : validPoly op = true)
    (memory : OperandMemory s (op.accesses s)) (p : polyInstruction (op.width,ast) = some op) :
    RetiresTo m op.width ast (op.step s) := by
  generalize width : op.width = bytes at p ⊢
  unfold polyInstruction at p
  split at p
  next y x d =>
    obtain rfl := Option.some.inj p
    cases x; cases y; cases d; subst bytes
    exact poly_mul_retires m s view false _ _ _
  next y x d =>
    obtain rfl := Option.some.inj p
    cases x; cases y; cases d; subst bytes
    exact poly_mul_retires m s view true _ _ _
  next y x d =>
    obtain rfl := Option.some.inj p
    cases x; cases y; cases d; subst bytes
    exact poly_sltu_retires m s view _ _ _
  next =>
    cases eq : chachaInstruction (bytes,ast) with
    | none => simp [eq] at p
    | some inner =>
      have same : Crypto.Poly1305.RISCV64.Op.core inner = op := by simpa [eq] using p
      subst op
      subst bytes
      exact chachaOperand_retire board view even valid memory eq

end Crypto.RISCV64.SailPort
