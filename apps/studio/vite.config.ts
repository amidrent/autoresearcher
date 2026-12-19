import { defineConfig } from 'vite'

export default defineConfig({
  base: './',
  plugins: [{
    name: 'math-woff2',
    enforce: 'pre',
    transform(css, id) {
      if (id.endsWith('/katex/dist/katex.min.css')) {
        return css.replace(/,url\(fonts\/[^)]+\.(?:woff|ttf)\) format\("(?:woff|truetype)"\)/g, '')
      }
    },
  }],
  build: {
    assetsInlineLimit: 0,
    license: { fileName: 'licenses.md' },
    rolldownOptions: {
      output: {
        codeSplitting: { groups: [{ name: 'math', test: /node_modules\/katex\// }] },
        minify: { mangle: { reserved: ['bb', 'BB', 'Bb', 'bB'] } },
      },
    },
  },
})
