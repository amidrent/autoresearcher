import { createRoot } from 'react-dom/client'
import '@fontsource-variable/ibm-plex-sans'
import '@fontsource-variable/jetbrains-mono'
import 'katex/dist/katex.min.css'
import './base.css'
import './layout.css'
import './workspace.css'
import './inspector.css'
import './mobile.css'
import { applyTheme, defaults } from './theme'
import { Gateway } from './ServerConnect'

applyTheme(defaults)
createRoot(document.getElementById('root')!).render(<Gateway />)
