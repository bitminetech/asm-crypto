import Proofs.KzgVerifyKzgProof.Worker

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyKzgProof

variable {v : Input} {a b : VerifyImpl.Input}

theorem Decoded.unique (h : Decoded v a) (k : Decoded v b) : a = b := by
  obtain ⟨c,z,y,p,hc,hz,hy,hp,rfl⟩ := h
  obtain ⟨d,u,w,q,gc,gz,gy,gp,rfl⟩ := k
  rw [hc] at gc
  rw [hz] at gz
  rw [hy] at gy
  rw [hp] at gp
  cases gc
  cases gz
  cases gy
  cases gp
  rfl

#print axioms Decoded.unique

end Crypto.Kzg.VerifyKzgProof
