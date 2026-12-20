import Models.KzgVerifyBlobKzgProofBatchImage
import Models.KzgVerifyCellKzgProofBatchImage
import Models.KzgRecoverCellsAndKzgProofsImage

namespace Crypto.Kzg.BatchImages

inductive Wrapper where
  | blob
  | cell
  | recover

end Crypto.Kzg.BatchImages
